theorem contrapositive (a b : Prop) (h : a → b) : (¬ b → ¬ a) := by
  solution!
    intro hnb ha
    apply hnb
    apply h
    exact ha
