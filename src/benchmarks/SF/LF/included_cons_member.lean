-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 07-Lists.lean:994.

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

-- ADDED for standalone compilation: inline dependency member; copied from Lists.lean.
def member (n : Nat) (l : NatList) : Bool :=
  match l with
  | [] => false
  | h :: t => bif n == h then true else member n t

-- ADDED for standalone compilation: inline dependency removeOne; copied from Lists.lean.
def removeOne (n : Nat) (l : NatList) : NatList :=
  match l with
  | [] => nil
  | h :: t => bif n == h then t else h :: removeOne n t

-- ADDED for standalone compilation: inline dependency included; copied from Lists.lean.
def included (l₁ l₂ : NatList) : Bool :=
  match l₁ with
  | [] => true
  | h :: t => member h l₂ && included t (removeOne h l₂)

-- ADDED marker: the requested source theorem follows.
theorem included_cons_member (n : Nat) (l₁ l₂ : NatList)
  (h : member n l₂ = true) :
    included (cons n l₁) l₂ = included l₁ (removeOne n l₂) := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  rw [included, h, Bool.true_and]

-- ADDED for standalone compilation: close the restored source namespaces.
end NatList
end Lists

