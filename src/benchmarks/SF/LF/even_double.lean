-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2153.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency Nat.even; copied/adapted from Logic.lean or UsingLean.lean.
def Nat.even (n : Nat) : Bool :=
  match n with
  | 0 => true
  | 1 => false
  | n + 2 => even n

-- ADDED for standalone compilation: inline dependency Nat.double; copied/adapted from Logic.lean or UsingLean.lean.
def Nat.double (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => double n' + 2

-- ADDED for standalone compilation: inline dependency Nat.double_zero; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.double_zero : double 0 = 0 := by rfl

-- ADDED for standalone compilation: inline dependency Nat.double_succ; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.double_succ (n : Nat) : (n + 1).double = n.double + 2 := by rfl

-- ADDED marker: the requested source theorem follows.
theorem even_double (k : Nat) :
    Nat.even (Nat.double k) = true := by
  induction k with
  | zero => rw [Nat.double_zero]; rfl
  | succ k' ih => rw [Nat.double_succ]; exact ih

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

