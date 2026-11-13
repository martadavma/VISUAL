# IR: claimgraph — Lean 4 → claim-graph JSON

Extracts a claim graph (hypotheses, lemmas, `have` steps, case splits, goal;
edges `uses` / `case_of`) from the elaborated proof term of a Lean 4 declaration.

## Use

    in the Lean filea used add:  
        import ClaimGraph          (at the top)
        #claim_graph foo           (at the end, to print JSON as an info message)
        #claim_graph foo "build/foo.json"  (at the end, write JSON to a file)

    on terminal:
        lake build
        lake env lean benchmarks/example.lean 

## Test on a set of files
    
    lake build
    python3 ir_correctness_test.py

Compares the extractor output for `TODO` against `TODO.json`.
Uses Lean 4.22.0 (see `lean-toolchain`). Pretty-printed lemma statements can 
differ across Lean/core versions: if only a lemma `text` differs after a 
toolchain bump, review it and re-freeze the test files.
