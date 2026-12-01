
import IALCTermination.TableauState

/-!
# Tableau State Invariants

This module defines structural well-formedness
conditions for tableau states.
-/

universe u

variable {World Formula Role : Type u}



/-! ## Structural Invariants -/

/-- Every signed formula refers to an existing world. -/
def BranchWorldsValid
    (S : TableauState World Formula Role) : Prop :=
  ∀ sf ∈ S.branch, sf.world ∈ S.worlds


/-- Every expanded formula belongs to the branch. -/
def ExpandedWithinBranch
    (S : TableauState World Formula Role) : Prop :=
  S.expanded ⊆ S.branch


/-- Every generation edge connects existing worlds. -/
def GenerationWorldsValid
    (S : TableauState World Formula Role) : Prop :=
  ∀ edge ∈ S.generation,
    edge.predecessor ∈ S.worlds ∧
    edge.generated ∈ S.worlds


/-- Every refinement edge connects existing worlds. -/
def RefinementWorldsValid
    (S : TableauState World Formula Role) : Prop :=
  ∀ edge ∈ S.refinement,
    edge.source ∈ S.worlds ∧
    edge.target ∈ S.worlds


/-- Every role edge connects existing worlds. -/
def RoleWorldsValid
    (S : TableauState World Formula Role) : Prop :=
  ∀ edge ∈ S.roleEdges,
    edge.source ∈ S.worlds ∧
    edge.target ∈ S.worlds


/-- Structural well-formedness of a tableau state. -/
def TableauStateWellFormed
    (S : TableauState World Formula Role) : Prop :=
  BranchWorldsValid S ∧
  ExpandedWithinBranch S ∧
  GenerationWorldsValid S ∧
  RefinementWorldsValid S ∧
  RoleWorldsValid S


/-! ## Fundamental Properties -/

/-- Lemma 24.
Every expanded formula refers to an existing world
in a well-formed tableau state. -/
lemma expandedWorldsValid
    (S : TableauState World Formula Role)
    (h : TableauStateWellFormed S) :
    ∀ sf ∈ S.expanded, sf.world ∈ S.worlds := by
  intro sf hsf
  have hBranch : sf ∈ S.branch :=
    h.2.1 hsf
  exact h.1 sf hBranch


/-! ## Closure and Role Invariants -/

/-- Every formula occurring in the branch
belongs to the finite closure. -/
def BranchWithinClosure
    (S : TableauState World Formula Role)
    (closure : Finset Formula) : Prop :=
  ∀ sf ∈ S.branch, sf.formula ∈ closure


/-- Every generation kind is admissible with
respect to the finite set of roles. -/
def GenerationWithinRoles
    (S : TableauState World Formula Role)
    (roles : Finset Role) : Prop :=
  ∀ edge ∈ S.generation,
    GenerationKindWithinRoles edge.kind roles


/-- Every role edge uses a role belonging
to the finite set of roles. -/
def RoleEdgesWithinRoles
    (S : TableauState World Formula Role)
    (roles : Finset Role) : Prop :=
  ∀ edge ∈ S.roleEdges, edge.role ∈ roles


/-- Closure and role admissibility of a tableau state. -/
def TableauStateWithinClosure
    (S : TableauState World Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role) : Prop :=
  BranchWithinClosure S closure ∧
  GenerationWithinRoles S roles ∧
  RoleEdgesWithinRoles S roles

/-- Lemma 25.
The expansion history remains within the closure
whenever the state is well-formed and all branch
formulas belong to the closure. -/
lemma expandedWithinClosure_of_wellFormed
    (S : TableauState World Formula Role)
    (closure : Finset Formula)
    (hWF : TableauStateWellFormed S)
    (hC : BranchWithinClosure S closure) :
    ExpandedWithinClosure S.expanded closure := by

  intro sf hsf

  have hBranch : sf ∈ S.branch :=
    hWF.2.1 hsf

  exact hC sf hBranch



section

variable [DecidableEq World]
variable [DecidableEq Formula]
variable [DecidableEq Role]

/-- Lemma 26.
Every generation edge in a well-formed and admissible
tableau state has a blocking configuration belonging
to the finite enumeration of configurations. -/

lemma stateBlockingConfiguration_mem
    (S : TableauState World Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (edge : GenerationEdge World Role)
    (hWF : TableauStateWellFormed S)
    (hC : TableauStateWithinClosure S closure roles)
    (hEdge : edge ∈ S.generation) :
    blockingConfigurationAt
      S.branch S.expanded edge closure ∈
        allBlockingConfigurations closure roles := by

  have hE : ExpandedWithinClosure S.expanded closure :=
    expandedWithinClosure_of_wellFormed
      S closure hWF hC.1

  have hG : GenerationKindWithinRoles edge.kind roles :=
    hC.2.1 edge hEdge

  exact blockingConfigurationAt_mem_allBlockingConfigurations
    S.branch S.expanded edge closure roles hE hG

end
