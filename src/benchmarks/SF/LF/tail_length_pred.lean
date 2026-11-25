-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 07-Lists.lean:1047.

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

-- ADDED for standalone compilation: inline dependency length; copied from Lists.lean.
def length (l : NatList) : Nat :=
  match l with
  | [] => 0
  | _ :: t => length t + 1

-- ADDED for standalone compilation: inline dependency length_nil; copied from Lists.lean.
theorem length_nil : [].length = 0 := by rfl

-- ADDED for standalone compilation: inline dependency length_cons; copied from Lists.lean.
theorem length_cons (n : Nat) (l : NatList) : (n :: l).length = l.length + 1 := by rfl

-- ADDED for standalone compilation: inline dependency tail; copied from Lists.lean.
def tail (l : NatList) : NatList :=
  match l with
  | [] => []
  | _ :: t => t

-- ADDED for standalone compilation: inline dependency tail_nil; copied from Lists.lean.
theorem tail_nil : [].tail = [] := by rfl

-- ADDED for standalone compilation: inline dependency tail_cons; copied from Lists.lean.
theorem tail_cons (h : Nat) (t : NatList) : (h :: t).tail = t := by rfl

-- ADDED marker: the requested source theorem follows.
theorem tail_length_pred (l : NatList) :
    l.length.pred = l.tail.length := by
  cases l with
  | nil       => rw [tail_nil, length_nil]; rfl
  | cons n l' => rw [tail_cons, length_cons]; rfl

-- ADDED for standalone compilation: close the restored source namespaces.
end NatList
end Lists

