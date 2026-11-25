-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1186.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency DiscrFun; copied/adapted from Logic.lean or UsingLean.lean.
def DiscrFun (n : Nat) : Prop :=
  match n with
  | 0 => True
  | _ + 1 => False

-- ADDED for standalone compilation: inline dependency discrFun_zero; copied/adapted from Logic.lean or UsingLean.lean.
theorem discrFun_zero : DiscrFun 0 := by constructor

-- ADDED for standalone compilation: inline dependency discrFun_succ; copied/adapted from Logic.lean or UsingLean.lean.
theorem discrFun_succ (n : Nat) : ¬ DiscrFun (n + 1) := by
  rw [DiscrFun]
  intro h
  assumption

-- ADDED marker: the requested source theorem follows.
theorem discr_example (n : Nat) : ¬ (0 = n + 1) := by
  intro h
  have hd : DiscrFun 0 := discrFun_zero
  -- CHANGED: use n, since hd will have type DiscrFun (n + 1).
  apply discrFun_succ n
  rw [h] at hd
  exact hd

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

