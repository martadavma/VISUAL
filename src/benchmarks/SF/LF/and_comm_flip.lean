-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2716.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency and_comm_eq; copied/adapted from Logic.lean or UsingLean.lean.
theorem and_comm_eq (a b : Prop) : (a ∧ b) = (b ∧ a) := by
  -- CHANGED in this inlined helper: explicit propext replaces the source's ext shorthand.
  apply propext
  exact and_comm

-- ADDED for standalone compilation: inline dependency and_assoc_eq; copied/adapted from Logic.lean or UsingLean.lean.
theorem and_assoc_eq (a b c : Prop) : ((a ∧ b) ∧ c) = (a ∧ (b ∧ c)) := by
  -- CHANGED in this inlined helper: explicit propext replaces the source's ext shorthand.
  apply propext
  exact and_assoc

-- ADDED marker: the requested source theorem follows.
theorem and_comm_flip (a b c : Prop) : (a ∧ b ∧ c) ↔ (c ∧ b ∧ a) := by
  rw [and_comm_eq b c, and_comm_eq a, and_assoc_eq]

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

