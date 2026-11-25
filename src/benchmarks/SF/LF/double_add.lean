-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 05-Induction.lean:594.

-- ADDED for standalone compilation: restore the original arithmetic namespace and custom natural-number type from Basics.lean.
namespace NatPlayground
inductive Nat : Type where
  | zero
  | succ (n : Nat)
namespace Nat

-- ADDED for standalone compilation: inline dependency double; copied from Basics.lean or Induction.lean.
def double (n : Nat) : Nat :=
  match n with
  | zero => zero
  | succ n' => succ (succ (double n'))

-- ADDED for standalone compilation: inline dependency double_zero; copied from Basics.lean or Induction.lean.
theorem double_zero : double zero = zero := by rfl

-- ADDED for standalone compilation: inline dependency double_succ; copied from Basics.lean or Induction.lean.
theorem double_succ (n : Nat) : double (succ n) = succ (succ (double n)) := by rfl

-- ADDED for standalone compilation: inline dependency add; copied from Basics.lean or Induction.lean.
def add (n : Nat) (m : Nat) : Nat :=
  match m with
  | zero => n
  | succ m' => succ (add n m')
scoped infixl:65 " + " => add

-- ADDED for standalone compilation: inline dependency add_zero; copied from Basics.lean or Induction.lean.
theorem add_zero : ∀ n : Nat, n + zero = n := by
  intro n
  rfl

-- ADDED for standalone compilation: inline dependency add_succ; copied from Basics.lean or Induction.lean.
theorem add_succ : ∀ n m : Nat, n + succ m = succ (n + m) := by
  intro n m
  rfl

-- ADDED for standalone compilation: inline dependency succ_add; copied from Basics.lean or Induction.lean.
theorem succ_add (n m : Nat) :
    (succ n) + m = succ (n + m) := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  induction m
  case zero =>
    rewrite [add_zero, add_zero]
    rfl
  case succ m' ih =>
    rewrite [add_succ, add_succ, ih]
    rfl

-- ADDED for standalone compilation: restore the source reducibility setting for add.
attribute [irreducible] add

-- ADDED for standalone compilation: restore the source reducibility setting for double.
attribute [irreducible] double

-- ADDED marker: the requested source theorem follows.
theorem double_add (n : Nat) : double n = n + n := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  induction n with
  | zero       => rw [add_zero, double_zero]
  | succ n' ih => rw [double_succ, ih, add_succ, succ_add]

-- ADDED for standalone compilation: close the restored source namespaces.
end Nat
end NatPlayground

