theorem de_morgan_not_or {a b : Prop} (h : ¬ (a ∨ b)) : ¬ a ∧ ¬ b := by
  solution!
    constructor
    · intro ha
      apply h
      left
      exact ha
    · intro hb
      apply h
      right
      exact hb
