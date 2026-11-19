theorem double_neg (a : Prop) (ha : a) : ¬ ¬ a := by
  workinclass!
    intro h; apply h; exact ha
