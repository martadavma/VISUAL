-- ADDED for standalone compilation: use only Lean's bundled libraries and tactics.
import Lean

-- ADDED provenance: target proof from 08-Logic.lean:737.

-- ADDED for standalone compilation: avoid collisions with existing Lean library declarations; target names gain the prefix Standalone.
namespace Standalone

-- ADDED for standalone compilation: resolve the source short names of standard Nat and Bool library declarations.
open Nat Bool

-- ADDED marker: the requested source theorem follows.
theorem Nat.zero_or_succ (n : Nat) : n = 0 ∨ n = (n - 1).succ := by
  -- CHANGED: removed the course-only workinclass! wrapper; kept its proof steps.
  cases n with
  | zero => left; rfl
  | succ n => right; rfl

-- ADDED for standalone compilation: close the standalone namespace.
end Standalone

