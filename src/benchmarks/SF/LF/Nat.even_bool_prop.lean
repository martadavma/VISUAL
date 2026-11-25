-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2191.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED for standalone compilation: inline dependency Nat.double; copied/adapted from Logic.lean or UsingLean.lean.
def Nat.double (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n' + 1 => double n' + 2

-- ADDED for standalone compilation: inline dependency Nat.Even; copied/adapted from Logic.lean or UsingLean.lean.
def Nat.Even (x : Nat) : Prop := ∃ n : Nat, x = Nat.double n

-- ADDED for standalone compilation: inline dependency Nat.even; copied/adapted from Logic.lean or UsingLean.lean.
def Nat.even (n : Nat) : Bool :=
  match n with
  | 0 => true
  | 1 => false
  | n + 2 => even n

-- ADDED for standalone compilation: inline dependency Nat.even_succ; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.even_succ (n : Nat) :
    (n + 1).even = !(n.even) := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [even, ih, Bool.not_not]

-- ADDED for standalone compilation: inline dependency Nat.even_zero; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.even_zero : even 0 = true := by rfl

-- ADDED for standalone compilation: inline dependency Nat.double_zero; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.double_zero : double 0 = 0 := by rfl

-- ADDED for standalone compilation: inline dependency Nat.double_succ; copied/adapted from Logic.lean or UsingLean.lean.
theorem Nat.double_succ (n : Nat) : (n + 1).double = n.double + 2 := by rfl

-- ADDED for standalone compilation: inline dependency even_double_conv; copied/adapted from Logic.lean or UsingLean.lean.
theorem even_double_conv (n : Nat) : ∃ k : Nat,
    n = bif Nat.even n then Nat.double k else Nat.double k + 1 := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  induction n with
  | zero =>
    rw [Nat.even_zero]
    exists 0  -- (`0 = Nat.double 0` is closed by `exists`'s final `rfl`)
  | succ n' ihn =>
    obtain ⟨k', ihk⟩ := ihn
    rw [Nat.even_succ]
    cases h : Nat.even n' with
    | false =>
      rw [h] at ihk; rw [not] at *; rw [Bool.cond_false] at ihk
      exists (k' + 1); rw [ihk, Bool.cond_true, Nat.double_succ]
    | true =>
      rw [h] at ihk; rw [not] at *; rw [Bool.cond_true] at ihk
      exists k'; congr

-- ADDED for standalone compilation: inline dependency even_double; copied/adapted from Logic.lean or UsingLean.lean.
theorem even_double (k : Nat) :
    Nat.even (Nat.double k) = true := by
  induction k with
  | zero => rw [Nat.double_zero]; rfl
  | succ k' ih => rw [Nat.double_succ]; exact ih

-- ADDED marker: the requested source theorem follows.
theorem Nat.even_bool_prop (n : Nat) : Nat.even n = true ↔ Even n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := even_double_conv n
    rw [h] at hk; rw [Bool.cond_true] at hk; rw [Even]; exists k
  · intro ⟨k, hk⟩; rw [hk]; apply even_double

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

