import ClaimGraph

theorem or_elim_example (p q r : Prop)
    (h : p ∨ q) (hpr : p → r) (hqr : q → r) : r := by
  cases h with
  | inl hp => exact hpr hp
  | inr hq => exact hqr hq

#claim_graph foo "build/or_elim_example.json"
