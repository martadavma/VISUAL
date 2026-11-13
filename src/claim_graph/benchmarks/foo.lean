import ClaimGraph

theorem foo (a b : Nat) (h : a ≤ b) : a < b + 1 := by
  have h1 : b < b + 1 := Nat.lt_succ_self b
  exact Nat.lt_of_le_of_lt h h1

#claim_graph foo "build/foo.json"
