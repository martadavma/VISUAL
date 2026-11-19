theorem or_associate (a b c : Prop) : a ∨ (b ∨ c) ↔ (a ∨ b) ∨ c := by
  solution!
    constructor
    · intro h
      obtain ha | (hb | hc) := h
      · left; left; exact ha
      · left; right; exact hb
      · right; exact hc
    · intro h
      obtain (ha | hb) | hc := h
      · left; exact ha
      · right; left; exact hb
      · right; right; exact hc
