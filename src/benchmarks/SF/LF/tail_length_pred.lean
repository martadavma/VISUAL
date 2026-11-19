theorem tail_length_pred (l : NatList) :
    l.length.pred = l.tail.length := by
  cases l with
  | nil       => rw [tail_nil, length_nil]; rfl
  | cons n l' => rw [tail_cons, length_cons]; rfl
