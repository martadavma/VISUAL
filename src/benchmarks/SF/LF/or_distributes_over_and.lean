-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1345.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem or_distributes_over_and (a b c : Prop) :
    a ∨ (b ∧ c) ↔ (a ∨ b) ∧ (a ∨ c) := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · intro h
    obtain ha | ⟨hb, hc⟩ := h
    · constructor
      · left; exact ha
      · left; exact ha
    · constructor
      · right; exact hb
      · right; exact hc
  · intro h
    obtain ⟨ha | hb, ha | hc⟩ := h
    · left; exact ha
    · left; exact ha
    · left; exact ha
    · right; exact ⟨hb, hc⟩

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

