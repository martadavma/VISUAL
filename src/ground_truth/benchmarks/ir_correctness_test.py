#!/usr/bin/env python3
"""Run the Lean extractor on every tests/golden/*.lean and compare the emitted
JSON with the matching *.ir.json. Comparison is on parsed JSON (key order is
irrelevant); node and edge lists must match in order, since the extractor's
ordering is deterministic and part of the spec.

Usage (from the benchmarks folder):  python3 ir_correctness_test.py [name ...]
"""
import json, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GOLDEN = ROOT / "tests" / "golden"


def diff(path, a, b, out):
    if type(a) != type(b):
        out.append(f"{path}: type {type(a).__name__} != {type(b).__name__}")
    elif isinstance(a, dict):
        for k in sorted(set(a) | set(b)):
            if k not in a: out.append(f"{path}.{k}: missing in actual")
            elif k not in b: out.append(f"{path}.{k}: unexpected in actual")
            else: diff(f"{path}.{k}", a[k], b[k], out)
    elif isinstance(a, list):
        if len(a) != len(b):
            out.append(f"{path}: length {len(a)} != {len(b)}")
        for i, (x, y) in enumerate(zip(a, b)):
            diff(f"{path}[{i}]", x, y, out)
    elif a != b:
        out.append(f"{path}: expected {a!r}, got {b!r}")


def main():
    names = sys.argv[1:] or sorted(p.name[:-len(".lean")] for p in GOLDEN.glob("*.lean"))
    failed = 0
    for name in names:
        src = GOLDEN / f"{name}.lean"
        r = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT,
                           capture_output=True, text=True)
        actual_path = ROOT / "build" / f"{name}.json"
        if r.returncode != 0 or not actual_path.exists():
            print(f"FAIL {name}: Lean error\n{r.stdout}{r.stderr}")
            failed += 1
            continue
        expected = json.loads((GOLDEN / f"{name}.ir.json").read_text())
        actual = json.loads(actual_path.read_text())
        problems = []
        diff("$", expected, actual, problems)
        if problems:
            failed += 1
            print(f"FAIL {name}")
            for p in problems: print("   ", p)
        else:
            print(f"ok   {name}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
