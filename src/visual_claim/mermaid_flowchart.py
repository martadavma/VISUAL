# Syntax-only parser for Mermaid flowcharts (``flowchart`` / ``graph``).

# This module makes no semantic decisions.  It reads a Mermaid file and returns what
# the file literally says: nodes (id, label, shape, classes), edges (endpoints, label,
# line style, arrowheads), subgraphs and class definitions.  Deciding what a node
# *means* (goal, hypothesis, ...) is done elsewhere (``mermaid_ir.py``).

# Nothing is dropped silently.  Every non-blank line ends up in one of three places:

# * the graph itself (``Flowchart.nodes`` / ``edges`` / ``groups`` / ``class_defs``),
# * ``Flowchart.ignored``  -- valid Mermaid with no graph meaning (comments, ``style``,
#   ``linkStyle``, ``click``, front matter, ...),
# * ``Flowchart.unparsed`` -- text this parser does not understand.

# Supported: node shapes (``[]  ()  {}  [[]]  [()]  (())  ([])  {{}}  [//]  [\\\\]  >]``
# and ``A@{ shape: ..., label: "..." }``), quoted / markdown labels, ``:::class``,
# chains (``A --> B --> C``), ``A & B --> C``, every arrow type, edge text in all three
# spellings (``-->|t|``, ``-- t -->``, ``-. t .->``), subgraphs, ``classDef`` / ``class``,
# ``;`` separators, ``%%`` comments and front matter.
# TODO: make sure these are enough

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Tuple

__all__ = [
    "Edge",
    "Flowchart",
    "Group",
    "MermaidSyntaxError",
    "Node",
    "UnsupportedDiagram",
    "parse_flowchart",
]

Note = Tuple[int, str, str]  # (line number, text, reason)


class MermaidSyntaxError(Exception):
    """The text is not a flowchart this parser can read."""


class UnsupportedDiagram(MermaidSyntaxError):
    """A Mermaid diagram of another type (sequence, class, state, ...)."""


@dataclass
class Node:
    id: str
    label: str  # text shown in the box (the id itself if no label was written)
    shape: str = "rect"
    classes: List[str] = field(default_factory=list)
    label_is_default: bool = True  # True when no label was written
    markdown: bool = False


@dataclass
class Edge:
    src: str
    dst: str
    label: Optional[str] = None
    line_style: str = "solid"  # solid | thick | dotted | invisible
    head: str = "arrow"  # arrow | cross | circle | none
    tail: str = "none"
    edge_id: Optional[str] = None
    line: int = 0


@dataclass
class Group:
    id: str
    title: str
    parent: Optional[str] = None
    members: List[str] = field(default_factory=list)


@dataclass
class Flowchart:
    source: str = "<string>"
    direction: Optional[str] = None
    nodes: Dict[str, Node] = field(default_factory=dict)  # in order of first appearance
    edges: List[Edge] = field(default_factory=list)  # in source order
    groups: Dict[str, Group] = field(default_factory=dict)
    class_defs: Dict[str, Dict[str, str]] = field(default_factory=dict)
    ignored: List[Note] = field(default_factory=list)
    unparsed: List[Note] = field(default_factory=list)
    warnings: List[str] = field(default_factory=list)


# --------------------------------------------------------------------------- #
# Lexical pieces
# --------------------------------------------------------------------------- #

_ID = re.compile(r"\w+(?:-\w+)*")
_SEMI = re.compile(r";")
_AMP = re.compile(r"&")
_CLASS_SHORT = re.compile(r":::(\w[\w-]*)")
_KEYWORD = re.compile(
    r"(classDef|class|style|linkStyle|click|subgraph|end|direction|accTitle|accDescr)"
    r"(?=[\s;:{]|$)"
)
# ``e1@{ animate: true }`` sets edge properties; ``A@{ shape: .., label: .. }`` is a node.
_EDGE_PROPS = re.compile(r"\w+@\{(?![^}]*\b(?:shape|label)\s*:)[^}]*\}")
_HEADER = re.compile(r"(?:flowchart|graph)(?:-elk)?(?:[ \t]+(TB|TD|BT|RL|LR))?[ \t]*(?=;|$)")
_OTHER_DIAGRAM = re.compile(
    r"(sequenceDiagram|classDiagram|stateDiagram(?:-v2)?|erDiagram|journey|gantt|pie|"
    r"requirementDiagram|gitGraph|mindmap|timeline|quadrantChart|sankey(?:-beta)?|"
    r"xychart(?:-beta)?|block(?:-beta)?|packet(?:-beta)?|architecture(?:-beta)?|kanban|"
    r"radar(?:-beta)?|C4\w*)\b"
)

# Node shapes: (opening, [(closing, shape), ...]); longer openings first.
_SHAPES: List[Tuple[str, List[Tuple[str, str]]]] = [
    ("(((", [(")))", "double_circle")]),
    ("((", [("))", "circle")]),
    ("([", [("])", "stadium")]),
    ("[[", [("]]", "subroutine")]),
    ("[(", [(")]", "cylinder")]),
    ("{{", [("}}", "hexagon")]),
    ("[/", [("/]", "parallelogram"), ("\\]", "trapezoid")]),
    ("[\\", [("\\]", "parallelogram_alt"), ("/]", "trapezoid_alt")]),
    ("[", [("]", "rect")]),
    ("(", [(")", "round")]),
    ("{", [("}", "rhombus")]),
    (">", [("]", "asymmetric")]),
]

# Arrows written without inline text:  -->  ---  -.->  ==>  --x  o--o  <-->  ~~~
_PLAIN_LINK = re.compile(
    r"(?:(?P<eid>\w+)@)?(?P<tail>[<xo])?"
    r"(?P<body>-{2,}|={2,}|-\.+-|~{3,})(?P<head>[>xo])?"
)
# Arrows with inline text:  -- text -->   == text ==>   -. text .->
_INLINE_OPEN = re.compile(r"(?:(?P<eid>\w+)@)?(?P<tail>[<xo])?(?P<open>--|==|-\.)(?=\s)")
_INLINE_CLOSE = re.compile(r"(?P<body>-{2,}|={2,}|\.+-)(?P<head>[>xo])?")
_INLINE_CLOSE_SEARCH = re.compile(r"(?<=\s)(?:-{2,}|={2,}|\.+-)[>xo]?(?=[\s\w]|$)")

_HEAD = {">": "arrow", "x": "cross", "o": "circle", None: "none"}
_TAIL = {"<": "arrow", "x": "cross", "o": "circle", None: "none"}
_TAIL_PAIRS_WITH = {"<": ">", "x": "x", "o": "o"}


class _Cursor:
    def __init__(self, text: str) -> None:
        self.s = text
        self.i = 0

    def eof(self) -> bool:
        return self.i >= len(self.s)

    def rest(self) -> str:
        return self.s[self.i:]

    def ws(self) -> None:
        while self.i < len(self.s) and self.s[self.i].isspace():
            self.i += 1

    def match(self, rx: "re.Pattern[str]") -> Optional["re.Match[str]"]:
        m = rx.match(self.s, self.i)
        if m:
            self.i = m.end()
        return m

    def startswith(self, prefix: str) -> bool:
        return self.s.startswith(prefix, self.i)

    def take_until(self, ch: str) -> str:
        j = self.s.find(ch, self.i)
        j = len(self.s) if j < 0 else j
        out = self.s[self.i:j]
        self.i = j
        return out


@dataclass
class _NodeRef:
    id: str
    label: Optional[str] = None
    shape: Optional[str] = None
    markdown: bool = False
    classes: List[str] = field(default_factory=list)


@dataclass
class _Link:
    label: Optional[str]
    line_style: str
    head: str
    tail: str
    edge_id: Optional[str]


def _unmarkdown(text: str) -> Tuple[str, bool]:
    """Mermaid markdown strings are written as "`text`"."""
    if len(text) >= 2 and text.startswith("`") and text.endswith("`"):
        return text[1:-1], True
    return text, False


# --------------------------------------------------------------------------- #
# Nodes
# --------------------------------------------------------------------------- #


def _read_label(
    s: str, i: int, closers: List[Tuple[str, str]]
) -> Tuple[str, int, str]:
    """Read a label starting at ``s[i]``; return (text, index after closer, shape)."""
    if i < len(s) and s[i] == '"':
        j = s.find('"', i + 1)
        if j < 0:
            raise MermaidSyntaxError("unterminated quoted label")
        k = j + 1
        while k < len(s) and s[k].isspace():
            k += 1
        for close, shape in closers:
            if s.startswith(close, k):
                return s[i + 1:j], k + len(close), shape
        raise MermaidSyntaxError("quoted label is not followed by its closing bracket")
    best: Optional[Tuple[int, str, str]] = None
    for close, shape in closers:
        j = s.find(close, i)
        if j >= 0 and (best is None or j < best[0]):
            best = (j, close, shape)
    if best is None:
        raise MermaidSyntaxError("label is not closed")
    j, close, shape = best
    return s[i:j], j + len(close), shape


def _read_shape(cur: _Cursor, ref: _NodeRef) -> None:
    for opener, closers in _SHAPES:
        if not cur.startswith(opener):
            continue
        try:
            text, end, shape = _read_label(cur.s, cur.i + len(opener), closers)
        except MermaidSyntaxError:
            continue
        cur.i = end
        ref.label, ref.markdown = _unmarkdown(text)
        ref.shape = shape
        return


def _read_at_props(cur: _Cursor, ref: _NodeRef) -> None:
    """``A@{ shape: rect, label: "text" }``"""
    start = cur.i + 2
    in_quote = False
    j = start
    while j < len(cur.s):
        ch = cur.s[j]
        if ch == '"':
            in_quote = not in_quote
        elif ch == "}" and not in_quote:
            break
        j += 1
    else:
        raise MermaidSyntaxError("'@{' is not closed")
    props = cur.s[start:j]
    cur.i = j + 1
    m = re.search(r'\blabel\s*:\s*(?:"([^"]*)"|([^,}]+))', props)
    if m:
        raw = m.group(1) if m.group(1) is not None else m.group(2).strip()
        ref.label, ref.markdown = _unmarkdown(raw)
    m = re.search(r"\bshape\s*:\s*([\w-]+)", props)
    if m:
        ref.shape = m.group(1)


def _parse_node(cur: _Cursor) -> Optional[_NodeRef]:
    m = cur.match(_ID)
    if not m:
        return None
    ref = _NodeRef(m.group(0))
    if cur.startswith("@{"):
        _read_at_props(cur, ref)
    else:
        _read_shape(cur, ref)
    while True:
        m = cur.match(_CLASS_SHORT)
        if not m:
            break
        ref.classes.append(m.group(1))
    return ref


# --------------------------------------------------------------------------- #
# Links
# --------------------------------------------------------------------------- #


def _style_of(body: str) -> str:
    if "." in body:
        return "dotted"
    return {"-": "solid", "=": "thick", "~": "invisible"}[body[0]]


def _make_link(
    eid: Optional[str], tail: Optional[str], style: str, body: str, head: Optional[str]
) -> Optional[_Link]:
    if style in ("solid", "thick") and head is None and len(body) < 3:
        return None  # "--" alone is not an arrow
    if style == "invisible" and (head or tail):
        return None
    if tail is not None and _TAIL_PAIRS_WITH[tail] != head:
        return None
    return _Link(None, style, _HEAD[head], _TAIL[tail], eid)


def _read_pipe_label(cur: _Cursor) -> Optional[str]:
    """Optional ``|text|`` right after an arrow."""
    save = cur.i
    cur.ws()
    if not cur.startswith("|"):
        cur.i = save
        return None
    cur.i += 1
    cur.ws()
    if cur.startswith('"'):
        j = cur.s.find('"', cur.i + 1)
        if j < 0:
            raise MermaidSyntaxError("unterminated quoted edge label")
        text = cur.s[cur.i + 1:j]
        cur.i = j + 1
        cur.ws()
        if not cur.startswith("|"):
            raise MermaidSyntaxError("expected '|' after quoted edge label")
        cur.i += 1
        return _unmarkdown(text)[0]
    j = cur.s.find("|", cur.i)
    if j < 0:
        raise MermaidSyntaxError("unterminated edge label")
    text = cur.s[cur.i:j]
    cur.i = j + 1
    return _unmarkdown(text.strip())[0]


def _read_inline_text(cur: _Cursor) -> str:
    """Text of ``-- text -->`` (quoted, or unquoted up to the closing arrow)."""
    if cur.startswith('"'):
        j = cur.s.find('"', cur.i + 1)
        if j < 0:
            raise MermaidSyntaxError("unterminated quoted edge text")
        text = cur.s[cur.i + 1:j]
        cur.i = j + 1
        cur.ws()
        return text
    m = _INLINE_CLOSE_SEARCH.search(cur.s, cur.i)
    if m is None:
        raise MermaidSyntaxError("edge text is not followed by an arrow")
    text = cur.s[cur.i:m.start()].rstrip()
    cur.i = m.start()
    return text


def _read_link(cur: _Cursor) -> Optional[_Link]:
    m = _PLAIN_LINK.match(cur.s, cur.i)
    if m:
        body = m.group("body")
        link = _make_link(m.group("eid"), m.group("tail"), _style_of(body), body, m.group("head"))
        if link is not None:
            cur.i = m.end()
            link.label = _read_pipe_label(cur)
            return link
    m = _INLINE_OPEN.match(cur.s, cur.i)
    if m is None:
        return None
    opener_style = {"--": "solid", "==": "thick", "-.": "dotted"}[m.group("open")]
    cur.i = m.end()
    cur.ws()
    text = _read_inline_text(cur)
    close = cur.match(_INLINE_CLOSE)
    if close is None:
        raise MermaidSyntaxError("edge text is not followed by an arrow")
    body = close.group("body")
    if _style_of(body) != opener_style:
        raise MermaidSyntaxError("edge text is closed by a different kind of arrow")
    link = _make_link(m.group("eid"), m.group("tail"), opener_style, body, close.group("head"))
    if link is None:
        raise MermaidSyntaxError("malformed arrow")
    link.label = _unmarkdown(text.strip())[0]
    return link


# --------------------------------------------------------------------------- #
# Statements
# --------------------------------------------------------------------------- #


class _Parser:
    def __init__(self, chart: Flowchart) -> None:
        self.chart = chart
        self.stack: List[str] = []  # open subgraphs, innermost last

    def parse_line(self, text: str, lineno: int) -> None:
        cur = _Cursor(text)
        try:
            while True:
                cur.ws()
                while cur.match(_SEMI):
                    cur.ws()
                if cur.eof():
                    return
                commit = self._statement(cur, lineno)
                cur.ws()
                if not cur.eof() and not cur.match(_SEMI):
                    raise MermaidSyntaxError(f"unexpected text {cur.rest()[:30]!r}")
                if commit is not None:
                    commit()  # only once the whole statement parsed cleanly
        except MermaidSyntaxError as exc:
            self.chart.unparsed.append((lineno, text, str(exc)))

    def _statement(self, cur: _Cursor, lineno: int) -> Optional[Callable[[], None]]:
        m = cur.match(_EDGE_PROPS)
        if m:
            self.chart.ignored.append((lineno, m.group(0), "edge properties have no IR meaning"))
            return None
        m = cur.match(_KEYWORD)
        if m is None:
            return self._edge_statement(cur, lineno)
        kw = m.group(1)
        body = cur.take_until(";").strip()
        if kw == "classDef":
            self._class_def(body)
        elif kw == "class":
            self._class(body, lineno)
        elif kw == "subgraph":
            self._subgraph(body, lineno)
        elif kw == "end":
            if not self.stack:
                raise MermaidSyntaxError("'end' without a matching 'subgraph'")
            self.stack.pop()
        else:
            self.chart.ignored.append(
                (lineno, f"{kw} {body}".strip(), f"'{kw}' has no IR meaning")
            )
        return None

    # -- node / edge statements ------------------------------------------------

    def _group(self, cur: _Cursor) -> List[_NodeRef]:
        refs: List[_NodeRef] = []
        while True:
            cur.ws()
            ref = _parse_node(cur)
            if ref is None:
                raise MermaidSyntaxError(f"expected a node near {cur.rest()[:25]!r}")
            refs.append(ref)
            cur.ws()
            if not cur.match(_AMP):
                return refs

    def _edge_statement(self, cur: _Cursor, lineno: int) -> Callable[[], None]:
        groups = [self._group(cur)]
        links: List[_Link] = []
        while True:
            cur.ws()
            link = _read_link(cur)
            if link is None:
                break
            cur.ws()
            links.append(link)
            groups.append(self._group(cur))

        def commit() -> None:
            for grp in groups:
                for ref in grp:
                    self._touch(ref, lineno)
            for i, lk in enumerate(links):
                for a in groups[i]:
                    for b in groups[i + 1]:
                        self.chart.edges.append(
                            Edge(a.id, b.id, lk.label, lk.line_style, lk.head, lk.tail,
                                 lk.edge_id, lineno)
                        )

        return commit

    def _touch(self, ref: _NodeRef, lineno: int) -> None:
        chart = self.chart
        label = ref.label
        if label is not None and not label.strip():
            chart.warnings.append(f"line {lineno}: node {ref.id} has an empty label; using its id")
            label = None
        node = chart.nodes.get(ref.id)
        if node is None:
            group = chart.groups.get(ref.id)  # an edge may point at a subgraph
            default = group.title if group else ref.id
            node = Node(
                id=ref.id,
                label=label if label is not None else default,
                shape=ref.shape or ("subgraph" if group else "rect"),
                label_is_default=label is None,
                markdown=ref.markdown,
            )
            chart.nodes[ref.id] = node
        elif label is not None:
            if not node.label_is_default and node.label != label:
                chart.warnings.append(
                    f"line {lineno}: node {ref.id} redefined with a different label "
                    f"({node.label!r} -> {label!r}); the later one is used"
                )
            node.label, node.label_is_default, node.markdown = label, False, ref.markdown
            if ref.shape:
                node.shape = ref.shape
        for cls in ref.classes:
            if cls not in node.classes:
                node.classes.append(cls)
        if self.stack:
            members = chart.groups[self.stack[-1]].members
            if ref.id not in members:
                members.append(ref.id)

    # -- keyword statements ------------------------------------------------------

    def _class_def(self, body: str) -> None:
        m = re.fullmatch(r"(\S+)\s+(.+)", body)
        if not m:
            raise MermaidSyntaxError("classDef needs a class name and properties")
        props: Dict[str, str] = {}
        for part in re.split(r",(?![^()]*\))", m.group(2)):
            key, sep, value = part.partition(":")
            if sep:
                props[key.strip()] = value.strip()
        for name in m.group(1).split(","):
            self.chart.class_defs[name] = dict(props)

    def _class(self, body: str, lineno: int) -> None:
        m = re.fullmatch(r"(\S+)\s+(\S+)", body)
        if not m:
            raise MermaidSyntaxError("class needs node ids and a class name")
        cls = m.group(2)
        for nid in m.group(1).split(","):
            node = self.chart.nodes.get(nid)
            if node is None:
                self.chart.warnings.append(f"line {lineno}: class {cls!r} applied to unknown node {nid!r}")
            elif cls not in node.classes:
                node.classes.append(cls)

    def _subgraph(self, body: str, lineno: int) -> None:
        m = re.fullmatch(r'(\w+(?:-\w+)*)\s*\[\s*(?:"(.*)"|(.*?))\s*\]', body)
        if m:
            gid = m.group(1)
            title = m.group(2) if m.group(2) is not None else m.group(3)
        else:
            title = body.strip().strip('"')
            if not title:
                raise MermaidSyntaxError("subgraph without a title")
            gid = title
        if gid in self.chart.groups:
            self.chart.warnings.append(f"line {lineno}: subgraph {gid!r} declared twice")
        parent = self.stack[-1] if self.stack else None
        self.chart.groups[gid] = Group(gid, title, parent)
        self.stack.append(gid)


# --------------------------------------------------------------------------- #
# Entry point
# --------------------------------------------------------------------------- #


def parse_flowchart(text: str, source: str = "<string>") -> Flowchart:
    """Parse Mermaid flowchart text.

    Raises ``UnsupportedDiagram`` for other diagram types and ``MermaidSyntaxError``
    when there is no flowchart header at all.  Lines inside the flowchart that cannot
    be understood do not raise: they are collected in ``Flowchart.unparsed``.
    """
    chart = Flowchart(source=source)
    lines = text.lstrip("\ufeff").replace("\r\n", "\n").replace("\r", "\n").split("\n")

    start = 0
    if lines and lines[0].strip() == "---":  # YAML front matter
        close = next((k for k in range(1, len(lines)) if lines[k].strip() == "---"), None)
        if close is None:
            raise MermaidSyntaxError("front matter is not closed")
        for k in range(close + 1):
            if lines[k].strip():
                chart.ignored.append((k + 1, lines[k].strip(), "front matter"))
        start = close + 1

    parser = _Parser(chart)
    header_seen = False
    for k in range(start, len(lines)):
        lineno, stripped = k + 1, lines[k].strip()
        if not stripped:
            continue
        if stripped.startswith("%%"):
            chart.ignored.append((lineno, stripped, "comment or directive"))
            continue
        if not header_seen:
            m = _HEADER.match(stripped)
            if not m:
                kind = _OTHER_DIAGRAM.match(stripped)
                if kind:
                    raise UnsupportedDiagram(f"'{kind.group(1)}' diagrams are not supported")
                raise MermaidSyntaxError(
                    f"line {lineno}: expected a 'flowchart' or 'graph' header, found {stripped[:30]!r}"
                )
            chart.direction = m.group(1)
            header_seen = True
            parser.parse_line(stripped[m.end():], lineno)  # anything after "flowchart TD;"
            continue
        parser.parse_line(stripped, lineno)

    if not header_seen:
        raise MermaidSyntaxError("no flowchart header found")
    for gid in parser.stack:
        chart.warnings.append(f"subgraph {gid!r} is never closed with 'end'")
    return chart
