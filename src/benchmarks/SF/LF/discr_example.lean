theorem discr_example (n : Nat) : ¬ (0 = n + 1) := by
  intro h
  have hd : DiscrFun 0 := discrFun_zero
  apply discrFun_succ 0
  rw [h] at hd
  exact hd
