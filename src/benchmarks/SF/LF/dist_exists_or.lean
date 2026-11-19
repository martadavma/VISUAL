theorem dist_exists_or (α : Type) (p q : α → Prop) :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
  solution!
    constructor
    · intro h
      obtain ⟨x, hp | hq⟩ := h
      · left; exists x
      · right; exists x
    · intro h
      obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h
      · exists x; left; exact hx
      · exists x; right; exact hx
