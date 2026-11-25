-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:2393.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem orb_true_iff (b1 b2 : Bool) :
    (b1 || b2) = true ↔ b1 = true ∨ b2 = true := by
  -- CHANGED: removed the course-only solution! wrapper; kept its proof steps.
  constructor
  · intro h
    cases b1 with
    | false => rw [or] at h; right; exact h
    | true => rw [or] at h; left; rfl
  · intro h
    cases b1 with
    | false =>
      obtain h | h := h
      · contradiction
      · rw [or]; exact h
    | true => rw [or]

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

