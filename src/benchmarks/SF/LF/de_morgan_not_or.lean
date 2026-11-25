-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:945.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem de_morgan_not_or {a b : Prop} (h : ¬ (a ∨ b)) : ¬ a ∧ ¬ b := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · intro ha
    apply h
    left
    exact ha
  · intro hb
    apply h
    right
    exact hb

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

