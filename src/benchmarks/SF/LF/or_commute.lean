theorem or_commute (a b : Prop) (h : a ∨ b) : b ∨ a := by
  solution!
    obtain ha | hb := h
    · right; exact ha
    · left; exact hb
