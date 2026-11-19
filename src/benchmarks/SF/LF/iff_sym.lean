theorem iff_sym (a b : Prop) (h : a ↔ b) : b ↔ a := by
  workinclass!
    constructor
    · exact h.mpr
    · exact h.mp
