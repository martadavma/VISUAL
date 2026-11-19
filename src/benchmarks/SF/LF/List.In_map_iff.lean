theorem List.In_map_iff {α β : Type} {f : α → β} {xs : List α} {y : β} :
    In y (map f xs) ↔ ∃ x, f x = y ∧ In x xs := by
  constructor
  · solution!
      induction xs with
      | nil =>
        intro h; rw [map_nil] at h
        exfalso; apply List.In_nil; assumption
      | cons x' xs' ih =>
        intro h
        rw [List.map_cons, In_cons] at h
        obtain h | h := h
        · rw [h]; exists x'
          constructor
          · rfl
          · rw [In_cons]; left; rfl
        · obtain ⟨x', h₁, h₂⟩ := ih h
          exists x'
          constructor
          · exact h₁
          · rw [In_cons]; right; exact h₂
  · solution!
      intro ⟨x, h₁, h₂⟩
      rw [← h₁]; apply In_map; exact h₂
