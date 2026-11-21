# claimgraph — Lean 4 → claim-graph JSON (IR v0.2)

Extracts a claim graph (hypotheses, lemmas, `have` steps, case splits, goal) from the
elaborated proof term of a Lean 4 declaration. The format is defined by
`schema/claim_graph.schema.json`; the image parser outputs the same format.

## Use

    lake build                          # once, and whenever ClaimGraph.lean changes
    # in any Lean file:  import ClaimGraph
    #claim_graph foo                    -- print the JSON as an info message
    #claim_graph foo "build/foo.json"   -- write the JSON to a file

    lake env lean benchmarks/foo.lean   # run from the project root (the folder with lakefile.toml)

Output has one node / edge / context entry per line.

## Test

    python3 tests/run_golden.py         # extractor output == golden text, and passes the schema
    python3 tests/test_schema.py        # schema accepts/rejects the right documents
    python3 tests/show.py t_nat         # readable summary of build/t_nat.json
    lake env lean tests/extra/Extra.lean   # harder proofs (no golden yet; outputs are schema-checked by show.py)

Needs `pip install jsonschema`. Developed with Lean 4.22.0 (see `lean-toolchain`). If only a
lemma `text` differs after a toolchain bump, review it and re-freeze the golden.

## Edge semantics

Edges point from a conclusion to what it relies on.

- `uses` + `role: rule` — the thing being applied (a lemma, a constructor, or a hypothesis).
- `uses` + `role: premise`, `arg: i`, `of: <rule>` — a claim feeding the rule's i-th explicit argument.
- `uses` + `role: scrutinee` — the hypothesis a split takes apart.
- `uses` (no role) — plain dependency (e.g. the goal depends on a split, or a step `rw`/`simp` hides).
- `case_of` — case → its split.
- `closes` — the node being proved (goal, or the enclosing case/have for nested splits) → each of its cases.
  The semantic validator should therefore accept `closes` from `goal`, `case` and `have` nodes to `case` nodes.

## Policies (the spec the goldens encode)

- Node order: top-level hypotheses, lemmas by first use, steps in proof order (branch hypotheses
  right after their `case`), goal last. Ids `n0, n1, ...`. Edges sorted by (src, dst, kind, arg).
- Rule of a step: a theorem, axiom, constructor, `absurd` or `False.elim`, or a hypothesis.
  Other definitions (`Eq.ndrec`, `Eq.mpr`, ...) are transport and are never rules.
- A theorem or axiom merely mentioned inside an argument becomes a lemma node and a dependency.
- `justification`: `{"kind":"term"}`, or `{"kind":"tactic","name":"cases"|"induction"}` if the
  root of the proof is a split (looks through `have`s).
- `cases`/`induction` bookkeeping (generalization equation binders, trailing `Eq.refl`) is ignored.
- Recognized splits: `T.casesOn`, `T.casesAuxOn`, `T.rec` (single motive), `Nat.recAux`.

## Known limitations (v0)

- A premise that is itself an application is flattened: in `Nat.lt_of_lt_of_le h1 (Nat.le_succ_of_le h2)`
  both `h2` and `Nat.le_succ_of_le` appear as inputs of argument 1; the nesting is not recorded.
- Rewriting and automation (`rw`, `simp`, `omega`) collapse into plain `uses` edges or into
  auxiliary theorems such as `foo._proof_1_1`, which are cited like any theorem.
- `have`/`let` nested inside application arguments are not separate nodes.
- Not yet recognized: `rcases` patterns with `Exists`/`Iff` beyond what `casesOn` covers, `match`
  compiled to auxiliary `match_N` functions, `calc` chains, `Or.elim`-style term proofs (these
  are treated as an ordinary application: lemma = rule, the lambdas' references are premises).
