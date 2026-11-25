-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1290.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency ex_falso_quodlibet; copied/adapted from Logic.lean or UsingLean.lean.
theorem ex_falso_quodlibet (a : Prop) (h : False) : a := by
  cases h

-- ADDED for standalone compilation: inline dependency not_true_is_false; copied/adapted from Logic.lean or UsingLean.lean.
theorem not_true_is_false (b : Bool) (h : b ≠ true) : b = false := by
  cases b with
  | false => rfl
  | true =>
    rw [Ne, Not] at h
    apply ex_falso_quodlibet
    apply h
    rfl

-- ADDED marker: the requested source theorem follows.
theorem not_true_iff_false (b : Bool) : b ≠ true ↔ b = false := by
  constructor
  · apply not_true_is_false
  · intro h; rw [h]; intro h'; contradiction

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

