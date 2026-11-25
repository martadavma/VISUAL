-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1307.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem iff_trans (a b c : Prop) (h₁ : a ↔ b) (h₂ : b ↔ c) : a ↔ c := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · intro ha; apply h₂.mp; apply h₁.mp; exact ha
  · intro hb; apply h₁.mpr; apply h₂.mpr; exact hb

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

