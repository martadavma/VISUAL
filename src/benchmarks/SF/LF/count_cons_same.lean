-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 07-Lists.lean:785.

-- ADDED for standalone compilation: restore the custom list type and namespaces from Lists.lean.
namespace Lists
inductive NatList : Type where
  | nil
  | cons (n : Nat) (l : NatList)
namespace NatList

-- ADDED for standalone compilation: copy the source list notation so the theorem statement is unchanged.
scoped infixr:65 (priority := high) " :: " => cons
scoped macro (priority := high) "[" elems:term,* "]" : term => do
  elems.getElems.foldrM (``(cons $(⟨·⟩) $(⟨·⟩))) (← ``(nil))

-- ADDED for standalone compilation: make the library Bool conditional lemmas available by their source short names.
open Bool

-- ADDED for standalone compilation: inline dependency count; copied from Lists.lean.
def count (n : Nat) (l : NatList) : Nat :=
  match l with
  | [] => 0
  | h :: t => bif n == h then count n t + 1 else count n t

-- ADDED for standalone compilation: inline dependency count_cons_def; copied from Lists.lean.
theorem count_cons_def (n h : Nat) (t : NatList) :
    count n (h :: t) = bif n == h then count n t + 1 else count n t := by rfl

-- ADDED marker: the requested source theorem follows.
theorem count_cons_same (n₁ n₂ : Nat) (t : NatList)
  (h : (n₁ == n₂) = true) :
    count n₁ (n₂ :: t) = count n₁ t + 1 := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  rw [count_cons_def, h, cond_true]

-- ADDED for standalone compilation: close the restored source namespaces.
end NatList
end Lists

