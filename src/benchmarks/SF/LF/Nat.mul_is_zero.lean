-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:746.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem Nat.mul_is_zero (n m : Nat) (h : n * m = 0) : n = 0 ∨ m = 0 := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  cases m with
  | zero => right; rfl
  | succ m' =>
    cases n with
    | zero => left; rfl
    | succ n' =>
      rw [mul_succ, add_succ] at h
      contradiction

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

