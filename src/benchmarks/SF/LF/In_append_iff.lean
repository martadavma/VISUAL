-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2763.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency List.In; copied/adapted from Logic.lean or UsingLean.lean.
def List.In {α : Type} (x : α) (xs : List α) : Prop :=
  match xs with
  | [] => False
  | x' :: xs' => x = x' ∨ In x xs'

-- ADDED for standalone compilation: inline dependency List.In_cons; copied/adapted from Logic.lean or UsingLean.lean.
theorem List.In_cons {α : Type} {x x' : α} {xs : List α} :
  List.In x (x' :: xs) = (x = x' ∨ List.In x xs) := by rfl

-- ADDED marker: the requested source theorem follows.
theorem In_append_iff (α : Type) (l l' : List α) (x : α) :
    List.In x (l ++ l') ↔ List.In x l ∨ List.In x l' := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  induction l with
  | nil =>
    constructor
    · intro h; right; exact h
    · intro h; obtain ⟨⟨⟩⟩ | h := h; exact h
  | cons y ys ih => rw [List.cons_append, List.In_cons, List.In_cons, ih, or_assoc]

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

