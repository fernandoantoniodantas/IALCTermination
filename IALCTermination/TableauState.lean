
import IALCTermination.PairwiseBlocking

/-!
# Tableau State

This module defines the state of a tableau branch,
including worlds, signed formulas, expansion history,
generation edges, refinement edges, and role edges.
-/

universe u

/-! ## Relational Edges -/

/-- A refinement edge between two tableau worlds. -/
structure RefinementEdge (World : Type u) where
  source : World
  target : World
  deriving DecidableEq


/-- A role-labelled edge between two tableau worlds. -/
structure RoleEdge (World Role : Type u) where
  source : World
  target : World
  role   : Role
  deriving DecidableEq


/-! ## Tableau State -/

/-- The complete structural state of a tableau branch. -/
structure TableauState (World Formula Role : Type u) where
  worlds     : Finset World
  branch     : Branch World Formula
  expanded   : Expanded World Formula
  generation : GenerationGraph World Role
  refinement : Finset (RefinementEdge World)
  roleEdges  : Finset (RoleEdge World Role)
