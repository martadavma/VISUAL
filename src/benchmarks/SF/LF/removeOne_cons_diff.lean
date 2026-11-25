-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 07-Lists.lean:894.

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

-- ADDED for standalone compilation: inline dependency removeOne; copied from Lists.lean.
def removeOne (n : Nat) (l : NatList) : NatList :=
  match l with
  | [] => nil
  | h :: t => bif n == h then t else h :: removeOne n t

-- ADDED marker: the requested source theorem follows.
theorem removeOne_cons_diff (n₁ n₂ : Nat) (t : NatList)
  (h : (n₁ == n₂) = false) :
    removeOne n₁ (n₂ :: t) = n₂ :: removeOne n₁ t := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  rw [removeOne, h, cond_false]

-- ADDED for standalone compilation: close the restored source namespaces.
end NatList
end Lists

