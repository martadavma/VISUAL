-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1336.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency Nat.mul_is_zero; copied/adapted from Logic.lean or UsingLean.lean.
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

-- ADDED for standalone compilation: inline dependency Nat.factor_is_zero; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.factor_is_zero (n m : Nat)
  (h : n = 0 ∨ m = 0) : n * m = 0 := by
    cases h with
    /- `n = 0` -/
    | inl hn => rw [hn, Nat.zero_mul]
    /- `m = 0` -/
    | inr hm => rw [hm, Nat.mul_zero]

-- ADDED marker: the requested source theorem follows.
theorem mul_eq_0 (n m : Nat) :
    n * m = 0 ↔ n = 0 ∨ m = 0 := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · apply Nat.mul_is_zero
  · apply Nat.factor_is_zero

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

