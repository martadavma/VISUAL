-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:520.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem Nat.add_is_zero (n m : Nat) : n + m = 0 → n = 0 ∧ m = 0 := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  intro h
  cases m with
  | zero =>
    rw [Nat.add_zero] at h
    constructor
    · exact h
    · rfl
  | succ =>
    -- CHANGED: rewrite h, rather than the conjunction in the goal.
    rw [add_succ] at h
    contradiction

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

