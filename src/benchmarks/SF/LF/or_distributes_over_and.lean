theorem or_distributes_over_and (a b c : Prop) :
    a ∨ (b ∧ c) ↔ (a ∨ b) ∧ (a ∨ c) := by
  solution!
    constructor
    · intro h
      obtain ha | ⟨hb, hc⟩ := h
      · constructor
        · left; exact ha
        · left; exact ha
      · constructor
        · right; exact hb
        · right; exact hc
    · intro h
      obtain ⟨ha | hb, ha | hc⟩ := h
      · left; exact ha
      · left; exact ha
      · left; exact ha
      · right; exact ⟨hb, hc⟩
