-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:968.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem not_succ_pred_n : ¬ (∀ n : Nat, n.pred + 1 = n) := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  intro h
  have h0 := h 0
  rw [Nat.pred_zero] at h0
  contradiction

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

