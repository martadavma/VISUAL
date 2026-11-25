-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:879.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem contradiction_implies_anything (a b : Prop) (h : a ∧ ¬ a) : b := by
  -- CHANGED: removed the course-only workinclass! wrapper; kept its proof steps.
  obtain ⟨ha, hna⟩ := h
  -- CHANGED: replace the course-only "apply ... at" tactic by ordinary forward application.
  replace ha : False := hna ha
  cases ha

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

