-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2358.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency beq_eq_true; copied/adapted from Logic.lean or UsingLean.lean.
theorem beq_eq_true (n m : Nat) : (n == m) = true ↔ n = m := by
  rw [Nat.beq_eq_true_eq]

-- ADDED for standalone compilation: inline dependency BEq.refl; copied/adapted from Logic.lean or UsingLean.lean.
-- ADDED compatibility lemma: this Nat instance of reflexivity avoids relying on the library name BEq.refl.
theorem BEq.refl (n : Nat) : (n == n) = true :=
  (beq_eq_true n n).mpr rfl

-- ADDED marker: the requested source theorem follows.
theorem add_beq_true (n m p : Nat) (h : (n == m) = true) :
    (n + p == m + p) = true := by
  -- CHANGED: removed the course-only workinclass! wrapper; kept its proof steps.
  -- CHANGED: ordinary forward application replaces the course-only "apply ... at" tactic.
  replace h : n = m := (beq_eq_true n m).mp h
  rw [h, BEq.refl]

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

