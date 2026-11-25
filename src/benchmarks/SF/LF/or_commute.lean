-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:763.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem or_commute (a b : Prop) (h : a ∨ b) : b ∨ a := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  obtain ha | hb := h
  · right; exact ha
  · left; exact hb

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

