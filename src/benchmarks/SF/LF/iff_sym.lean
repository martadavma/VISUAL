-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:1284.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem iff_sym (a b : Prop) (h : a ↔ b) : b ↔ a := by
  -- CHANGED: removed the course-only workinclass! wrapper; kept its proof steps.
  constructor
  · exact h.mpr
  · exact h.mp

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

