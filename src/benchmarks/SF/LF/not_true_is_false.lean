theorem not_true_is_false (b : Bool) (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true =>
    rw [Ne, Not] at h
    apply ex_falso_quodlibet
    apply h
    rfl
