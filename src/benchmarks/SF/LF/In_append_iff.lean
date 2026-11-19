theorem In_append_iff (α : Type) (l l' : List α) (x : α) :
    List.In x (l ++ l') ↔ List.In x l ∨ List.In x l' := by
  solution!
    induction l with
    | nil =>
      constructor
      · intro h; right; exact h
      · intro h; obtain ⟨⟨⟩⟩ | h := h; exact h
    | cons y ys ih => rw [List.cons_append, List.In_cons, List.In_cons, ih, or_assoc]
