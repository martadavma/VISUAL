theorem List.In_map {α β : Type} {f : α → β} {xs : List α} {x : α}
  (h : In x xs) : In (f x) (map f xs) := by
  induction xs with
  | nil =>
    apply In_nil at h; contradiction
  | cons x' xs' ih =>
    rw [In_cons] at h
    obtain h | h := h
    · rw [h, map_cons, In_cons]; left; rfl
    · rw [map_cons, In_cons]; right; exact ih h
