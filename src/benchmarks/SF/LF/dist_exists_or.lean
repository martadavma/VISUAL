-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1457.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem dist_exists_or (α : Type) (p q : α → Prop) :
    (∃ x, p x ∨ q x) ↔ (∃ x, p x) ∨ (∃ x, q x) := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · intro h
    obtain ⟨x, hp | hq⟩ := h
    · left; exists x
    · right; exists x
  · intro h
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h
    · exists x; left; exact hx
    · exists x; right; exact hx

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

