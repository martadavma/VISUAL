theorem add_beq_true (n m p : Nat) (h : (n == m) = true) :
    (n + p == m + p) = true := by
  workinclass!
    apply (beq_eq_true n m).mp at h
    rw [h, BEq.refl]
