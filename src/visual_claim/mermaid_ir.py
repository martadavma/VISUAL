"""Merge Mermaid flowcharts into one relaxed IR with the shape of ``ir.schema.json``.

    python mermaid_ir.py a.mmd b.mmd c.mmd -o ir.json

Pipeline:  parse_flowchart (syntax only)  ->  lift  ->  merge  ->  one JSON.

* Every piece of text becomes a node: boxes *and* edge labels (a labelled edge
  ``X -->|t| Y`` becomes ``X -> [t] -> Y``).
* A node's kind comes only from an explicit keyword at the start of its text
  (``Goal:``, ``Hypothesis``, ``have``, ``Lemma``, ``Case``).  Everything else stays
  ``"UNKNOWN"``, for the matcher to decide.  Mermaid class names and shapes are
  *not* used.
* Nodes from any file with the same normalized statement are one node; their edges
  are combined.  A concrete kind beats UNKNOWN; two different concrete kinds give
  UNKNOWN plus ``kind_candidates``.
* Files are processed in sorted filename order, so the output is reproducible.
"""
from __future__ import annotations

import argparse
import html
import json
import re
import sys
import unicodedata
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from mermaid_flowchart import Flowchart, MermaidSyntaxError, parse_flowchart

SCHEMA_VERSION = "0.1"
UNKNOWN = "UNKNOWN"

# First word of a label -> IR node kind.  Edit this table to change the rule.
KIND_KEYWORDS: Dict[str, str] = {
    "Goal": "goal",
    "Hypothesis": "hypothesis",
    "have": "have",
    "Lemma": "lemma",
    "Case": "case_split",
}
# Prefixes that are stripped from the statement but say nothing about the kind.
STRIP_ONLY_KEYWORDS: Set[str] = {"Conclusion"}


# --------------------------------------------------------------------------- #
# Text normalization and kind keywords
# --------------------------------------------------------------------------- #

_BR = re.compile(r"<br\s*/?>", re.IGNORECASE)
_ENTITY_NUM = re.compile(r"#(\d+);")
_ENTITY_NAMED = re.compile(r"#([A-Za-z][A-Za-z0-9]*);")
_KEYWORD_PREFIX = re.compile(r"(\w+)(?::\s*|\s+)(.+)")


def _decode_numeric(m: "re.Match[str]") -> str:
    try:
        return chr(int(m.group(1)))
    except (ValueError, OverflowError):
        return m.group(0)


def _decode_named(m: "re.Match[str]") -> str:
    decoded = html.unescape(f"&{m.group(1)};")
    return m.group(0) if decoded == f"&{m.group(1)};" else decoded


def normalize(text: str) -> str:
    """``<br/>`` -> space, Mermaid entity codes (``#35;``, ``#quot;``) decoded,
    Unicode NFC, whitespace collapsed.  Case is preserved (Lean is case-sensitive)."""
    text = _BR.sub(" ", text)
    text = _ENTITY_NUM.sub(_decode_numeric, text)
    text = _ENTITY_NAMED.sub(_decode_named, text)
    text = unicodedata.normalize("NFC", text)
    return " ".join(text.split())


def lift_label(label: str) -> Tuple[str, str]:
    """Return (kind, statement) for a label; kind is UNKNOWN without a keyword."""
    text = normalize(label)
    m = _KEYWORD_PREFIX.fullmatch(text)
    if m:
        word, rest = m.group(1), m.group(2).strip()
        if word in KIND_KEYWORDS:
            return KIND_KEYWORDS[word], rest
        if word in STRIP_ONLY_KEYWORDS:
            return UNKNOWN, rest
    return UNKNOWN, text


# --------------------------------------------------------------------------- #
# Merging
# --------------------------------------------------------------------------- #


class IRBuilder:
    """Accumulates the nodes and edges of any number of flowcharts."""

    def __init__(self) -> None:
        self._index: Dict[str, str] = {}  # statement -> node id
        self._stmt: Dict[str, str] = {}  # node id -> statement (also the set of used ids)
        self._kinds: Dict[str, Set[str]] = {}  # node id -> concrete kinds seen
        self._order: List[str] = []
        self._edges: Dict[Tuple[str, str], None] = {}
        self._next_label = 0

    # -- ids -------------------------------------------------------------------

    def _unique(self, preferred: str) -> str:
        if preferred not in self._stmt:
            return preferred
        n = 2
        while f"{preferred}_{n}" in self._stmt:
            n += 1
        return f"{preferred}_{n}"

    def _fresh_label_id(self) -> str:
        while f"e{self._next_label}" in self._stmt:
            self._next_label += 1
        gid = f"e{self._next_label}"
        self._next_label += 1
        return gid

    # -- nodes and edges -----------------------------------------------------------

    def _register(self, kind: str, statement: str, preferred_id: Optional[str] = None) -> str:
        gid = self._index.get(statement)
        if gid is None:
            gid = self._unique(preferred_id) if preferred_id else self._fresh_label_id()
            self._index[statement] = gid
            self._stmt[gid] = statement
            self._kinds[gid] = set()
            self._order.append(gid)
        if kind != UNKNOWN:
            self._kinds[gid].add(kind)
        return gid

    def _link(self, a: str, b: str, notes: List[str], line: int) -> None:
        if a == b:
            notes.append(f"line {line}: edge from {a!r} to itself (nodes with equal statements were merged)")
        self._edges.setdefault((a, b), None)

    def add(self, chart: Flowchart) -> List[str]:
        """Add one parsed flowchart.  Returns notes about things not represented."""
        notes: List[str] = []
        local: Dict[str, str] = {}
        for node in chart.nodes.values():  # boxes first, in order of appearance
            kind, statement = lift_label(node.label)
            local[node.id] = self._register(kind, statement, node.id)
        for edge in chart.edges:  # then edges; labelled edges get a node of their own
            if edge.line_style == "invisible":
                notes.append(
                    f"line {edge.line}: invisible link {edge.src} ~~~ {edge.dst} is layout only; skipped"
                )
                continue
            a, b = local[edge.src], local[edge.dst]
            if edge.label is not None and normalize(edge.label):
                kind, statement = lift_label(edge.label)
                mid = self._register(kind, statement)
                self._link(a, mid, notes, edge.line)
                self._link(mid, b, notes, edge.line)
            else:
                self._link(a, b, notes, edge.line)
        for group in chart.groups.values():
            members = ", ".join(group.members) or "none"
            notes.append(f"subgraph {group.id!r} (members: {members}) is not represented in the IR")
        return notes

    def result(self) -> Tuple[dict, List[str]]:
        notes: List[str] = []
        nodes = []
        for gid in self._order:
            kinds = sorted(self._kinds[gid])
            entry = {
                "id": gid,
                "kind": kinds[0] if len(kinds) == 1 else UNKNOWN,
                "statement": self._stmt[gid],
            }
            if len(kinds) > 1:
                entry["kind_candidates"] = kinds
                notes.append(f"node {gid} ({self._stmt[gid]!r}) has conflicting kinds {kinds}; left UNKNOWN")
            nodes.append(entry)
        edges = [{"from": a, "to": b, "kind": UNKNOWN} for (a, b) in self._edges]
        return {"schema_version": SCHEMA_VERSION, "nodes": nodes, "edges": edges}, notes


@dataclass
class IRResult:
    ir: dict
    report: dict

    @property
    def ok(self) -> bool:
        return bool(self.report["ok"])


def build_ir(sources: Iterable[Tuple[str, str]], strict: bool = False) -> IRResult:
    """Merge ``(name, mermaid_text)`` pairs into one IR.

    A file that is not a readable flowchart is skipped and reported; the rest are
    still merged.  Lines a file contains that the parser does not understand are
    reported too (and make ``ok`` false when ``strict``).
    """
    builder = IRBuilder()
    files: List[dict] = []
    ok = True
    for name, text in sorted(sources, key=lambda s: (Path(s[0]).name, s[0])):
        entry = {
            "file": name, "status": "ok", "error": None, "direction": None,
            "nodes": 0, "edges": 0, "ignored": [], "unparsed": [], "warnings": [],
        }
        files.append(entry)
        try:
            chart = parse_flowchart(text, source=name)
        except MermaidSyntaxError as exc:
            entry["status"], entry["error"] = "error", str(exc)
            ok = False
            continue
        entry["direction"] = chart.direction
        entry["nodes"], entry["edges"] = len(chart.nodes), len(chart.edges)
        entry["ignored"] = [{"line": n, "text": t, "reason": r} for n, t, r in chart.ignored]
        entry["unparsed"] = [{"line": n, "text": t, "reason": r} for n, t, r in chart.unparsed]
        entry["warnings"] = chart.warnings + builder.add(chart)
        if strict and chart.unparsed:
            ok = False
    ir, merge_notes = builder.result()
    return IRResult(ir, {"ok": ok, "files": files, "warnings": merge_notes})


# --------------------------------------------------------------------------- #
# Output
# --------------------------------------------------------------------------- #


def _block(name: str, items: List[dict]) -> str:
    if not items:
        return f'  "{name}": []'
    body = ",\n".join("    " + json.dumps(item, ensure_ascii=False) for item in items)
    return f'  "{name}": [\n{body}\n  ]'


def dumps_ir(ir: dict) -> str:
    """JSON text with each node and each edge on a single line."""
    return (
        "{\n"
        f'  "schema_version": {json.dumps(ir["schema_version"])},\n'
        + _block("nodes", ir["nodes"]) + ",\n"
        + _block("edges", ir["edges"]) + "\n"
        "}\n"
    )


# --------------------------------------------------------------------------- #
# Command line
# --------------------------------------------------------------------------- #


def _collect(inputs: Sequence[str]) -> List[Path]:
    files: List[Path] = []
    seen: Set[Path] = set()
    for item in inputs:
        p = Path(item)
        for f in (sorted(p.glob("*.mmd")) if p.is_dir() else [p]):
            key = f.resolve()
            if key not in seen:
                seen.add(key)
                files.append(f)
    return files


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        prog="mermaid_ir",
        description="Merge Mermaid flowcharts of one proof into a single relaxed IR JSON.",
    )
    ap.add_argument("inputs", nargs="+", help=".mmd files and/or directories containing them")
    ap.add_argument("-o", "--output", default="-", help="output JSON file (default: stdout)")
    ap.add_argument("--report", help="also write a JSON report (per-file warnings, ignored and unparsed lines)")
    ap.add_argument("--strict", action="store_true", help="exit with status 1 if any line was not understood")
    args = ap.parse_args(argv)

    sources: List[Tuple[str, str]] = []
    for path in _collect(args.inputs):
        try:
            sources.append((str(path), path.read_text(encoding="utf-8-sig")))
        except OSError as exc:
            print(f"error: cannot read {path}: {exc}", file=sys.stderr)
            return 2

    result = build_ir(sources, strict=args.strict)
    for f in result.report["files"]:
        if f["status"] == "error":
            print(f"error: {f['file']}: {f['error']}", file=sys.stderr)
        for u in f["unparsed"]:
            print(f"warning: {f['file']}:{u['line']}: not understood ({u['reason']}): {u['text']!r}", file=sys.stderr)
        for w in f["warnings"]:
            print(f"warning: {f['file']}: {w}", file=sys.stderr)
    for w in result.report["warnings"]:
        print(f"warning: {w}", file=sys.stderr)

    merged = [f for f in result.report["files"] if f["status"] == "ok"]
    if not merged:
        print("error: no file could be parsed; nothing written", file=sys.stderr)
        return 1

    text = dumps_ir(result.ir)
    if args.output == "-":
        try:
            sys.stdout.reconfigure(encoding="utf-8")  # type: ignore[attr-defined]
        except AttributeError:
            pass
        sys.stdout.write(text)
    else:
        Path(args.output).write_text(text, encoding="utf-8")
    if args.report:
        Path(args.report).write_text(json.dumps(result.report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"merged {len(merged)} file(s): {len(result.ir['nodes'])} nodes, {len(result.ir['edges'])} edges",
        file=sys.stderr,
    )
    return 0 if result.ok else 1


if __name__ == "__main__":
    sys.exit(main())
