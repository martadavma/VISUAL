theorem dist_not_exists (α : Type) (p : α → Prop) (h : ∀ x, p x) :
    ¬ (∃ x, ¬ p x) := by
  solution!
    intro ⟨x, hx⟩
    apply hx; apply h
