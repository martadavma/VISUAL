theorem iff_trans (a b c : Prop) (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c := by
  solution!
    constructor
    · intro ha; apply h₂.mp; apply h₁.mp; exact ha
    · intro hb; apply h₁.mpr; apply h₂.mpr; exact hb
