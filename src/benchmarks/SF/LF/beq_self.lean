-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 05-Induction.lean:430.

-- ADDED for standalone compilation: restore the original arithmetic namespace and custom natural-number type from Basics.lean.
namespace NatPlayground
inductive Nat : Type where
  | zero
  | succ (n : Nat)
namespace Nat

-- ADDED for standalone compilation: inline dependency beq; copied from Basics.lean or Induction.lean.
def beq (n m : Nat) : Bool :=
  match n with
  | zero => match m with
            | zero => true
            | succ _ => false
  | succ n' => match m with
               | zero => false
               | succ m' => beq n' m'
scoped infixl:30 " == " => beq

-- ADDED for standalone compilation: inline dependency zero_beq_zero; copied from Basics.lean or Induction.lean.
theorem zero_beq_zero : (zero == zero) = true := by rfl

-- ADDED for standalone compilation: inline dependency succ_beq_succ; copied from Basics.lean or Induction.lean.
theorem succ_beq_succ (n m : Nat) : (succ n == succ m) = (n == m) := by rfl

-- ADDED for standalone compilation: restore the source reducibility setting for beq.
attribute [irreducible] beq

-- ADDED marker: the requested source theorem follows.
theorem beq_self (n : Nat) : (n == n) = true := by
  -- CHANGED: removed the course-only workinclass! wrapper; kept its proof steps.
  induction n with
  | zero =>
    rewrite [zero_beq_zero]
    rfl
  | succ n' ih =>
    rewrite [succ_beq_succ]
    exact ih

-- ADDED for standalone compilation: close the restored source namespaces.
end Nat
end NatPlayground

