-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1616.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency List.In; copied/adapted from Logic.lean or UsingLean.lean.
def List.In {α : Type} (x : α) (xs : List α) : Prop :=
  match xs with
  | [] => False
  | x' :: xs' => x = x' ∨ In x xs'

-- ADDED for standalone compilation: inline dependency List.In_nil; copied/adapted from Logic.lean or UsingLean.lean.
theorem List.In_nil {α : Type} {x : α} : ¬ (List.In x []) := by
  rw [List.In]
  intro h
  assumption

-- ADDED for standalone compilation: inline dependency List.In_cons; copied/adapted from Logic.lean or UsingLean.lean.
theorem List.In_cons {α : Type} {x x' : α} {xs : List α} :
  List.In x (x' :: xs) = (x = x' ∨ List.In x xs) := by rfl

-- ADDED marker: the requested source theorem follows.
theorem List.In_map {α β : Type} {f : α → β} {xs : List α} {x : α}
  (h : In x xs) : In (f x) (map f xs) := by
  induction xs with
  | nil =>
    -- CHANGED: ordinary forward application replaces the course-only "apply ... at" tactic.
    replace h : False := In_nil h
    contradiction
  | cons x' xs' ih =>
    rw [In_cons] at h
    obtain h | h := h
    · rw [h, map_cons, In_cons]; left; rfl
    · rw [map_cons, In_cons]; right; exact ih h

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

