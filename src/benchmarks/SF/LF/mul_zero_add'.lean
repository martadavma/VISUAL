-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 05-Induction.lean:623.

-- ADDED for standalone compilation: restore the original arithmetic namespace and custom natural-number type from Basics.lean.
namespace NatPlayground
inductive Nat : Type where
  | zero
  | succ (n : Nat)
namespace Nat

-- ADDED for standalone compilation: inline dependency add; copied from Basics.lean or Induction.lean.
def add (n : Nat) (m : Nat) : Nat :=
  match m with
  | zero => n
  | succ m' => succ (add n m')
scoped infixl:65 " + " => add

-- ADDED for standalone compilation: inline dependency mul; copied from Basics.lean or Induction.lean.
def mul (n m : Nat) : Nat :=
  match m with
  | zero => zero
  | succ m' => mul n m' + n
scoped infixl:70 " * " => mul

-- ADDED for standalone compilation: inline dependency add_zero; copied from Basics.lean or Induction.lean.
theorem add_zero : ∀ n : Nat, n + zero = n := by
  intro n
  rfl

-- ADDED for standalone compilation: inline dependency add_succ; copied from Basics.lean or Induction.lean.
theorem add_succ : ∀ n m : Nat, n + succ m = succ (n + m) := by
  intro n m
  rfl

-- ADDED for standalone compilation: inline dependency zero_add; copied from Basics.lean or Induction.lean.
theorem zero_add (n : Nat) : zero + n = n := by
  induction n with
  | zero => /- n = zero -/
    rewrite [add_zero]
    rfl
  | succ n' ih => /- n = succ n' -/
    /-
      Goal: zero + (succ n') = succ n'
      We can rewrite `zero + (succ n')` to `succ (zero + n')`.
      Then we can rewrite with the induction hypothesis.
    -/
    rewrite [add_succ, ih]
    rfl

-- ADDED for standalone compilation: restore the source reducibility setting for add.
attribute [irreducible] add

-- ADDED for standalone compilation: restore the source reducibility setting for mul.
attribute [irreducible] mul

-- ADDED marker: the requested source theorem follows.
theorem mul_zero_add' (n m : Nat) :
    ((zero + n) + zero) * m = n * m := by
  have h : (zero + n) + zero = n := by
    rw [zero_add, add_zero]
  rw [h]

-- ADDED for standalone compilation: close the restored source namespaces.
end Nat
end NatPlayground

