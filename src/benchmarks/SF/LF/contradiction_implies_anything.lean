theorem contradiction_implies_anything (a b : Prop) (h : a ∧ ¬ a) : b := by
  workinclass!
    obtain ⟨ha, hna⟩ := h
    apply hna at ha
    cases ha
