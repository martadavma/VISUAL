theorem and_is_false (b1 b2 : Bool) (h : (b1 = false) ∨ (b2 = false)) :
    (b1 && b2) = false := by
  obtain hb1 | hb2 := h
  · rw [hb1, Bool.false_and]
  · rw [hb2, Bool.and_false]
