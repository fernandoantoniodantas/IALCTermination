
import IALCTermination.Blocking
import Mathlib.Logic.Relation

/-!
# Generation Relations and Ancestry

This module formalizes the generation relation between
tableau worlds and its reflexive-transitive closure.

Generation edges record the generating predecessor,
the generated world, and the kind of generation.

These definitions provide the relational foundation
for pairwise ancestor blocking.
-/

universe u

variable {World : Type u} [DecidableEq World]
variable {Role : Type u} [DecidableEq Role]


/-! ## Generation Edges -/

/-- A generation edge records the predecessor,
the generated world, and the generation kind. -/
structure GenerationEdge (World Role : Type u) where
  predecessor : World
  generated   : World
  kind        : GenerationKind Role
  deriving DecidableEq


/-- The finite set of generation edges associated
with a tableau branch. -/
abbrev GenerationGraph (World Role : Type u) :=
  Finset (GenerationEdge World Role)


/-! ## Generation Relation -/

/-- A world p directly generates a world v when
there exists a generation edge from p to v. -/
def Generates
    (G : GenerationGraph World Role)
    (p v : World) : Prop :=
  ∃ kind : GenerationKind Role,
    { predecessor := p,
      generated := v,
      kind := kind } ∈ G


/-- The ancestor relation is the reflexive-transitive
closure of the direct generation relation. -/
def GenerationAncestor
    (G : GenerationGraph World Role)
    (p v : World) : Prop :=
  Relation.ReflTransGen (Generates G) p v


/-! ## Fundamental Properties -/

-- Lemma 12. Every world is an ancestor of itself.
omit [DecidableEq World] [DecidableEq Role] in
lemma generationAncestor_refl
    (G : GenerationGraph World Role)
    (w : World) :
    GenerationAncestor G w w := by
  unfold GenerationAncestor
  exact Relation.ReflTransGen.refl


-- Lemma 13. Every direct generation relation is also an ancestor relation.

omit [DecidableEq World] [DecidableEq Role] in
lemma generates_implies_ancestor
    (G : GenerationGraph World Role)
    (p v : World)
    (h : Generates G p v) :
    GenerationAncestor G p v := by
  unfold GenerationAncestor
  exact Relation.ReflTransGen.single h


-- Lemma 14. The ancestor relation is transitive.
omit [DecidableEq World] [DecidableEq Role] in
lemma generationAncestor_trans
    (G : GenerationGraph World Role)
    (p v w : World)
    (h₁ : GenerationAncestor G p v)
    (h₂ : GenerationAncestor G v w) :
    GenerationAncestor G p w := by
  unfold GenerationAncestor at *
  exact Relation.ReflTransGen.trans h₁ h₂


variable {Formula : Type u} [DecidableEq Formula]

/-- Constructs the blocking configuration associated
with a generation edge in the current tableau state. -/
def blockingConfigurationAt
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (edge : GenerationEdge World Role)
    (closure : Finset Formula) :
    BlockingConfiguration Formula Role :=
  {
    predecessorType :=
      extendedTypeAt B expanded edge.predecessor closure
    generatedType :=
      extendedTypeAt B expanded edge.generated closure
    generationKind := edge.kind
  }

-- Lemma 15. The blocking configuration associated with a generation edge is admissible whenever the expansion history and the generation kind satisfy their respective invariants.
omit [DecidableEq Role] in
lemma blockingConfigurationAt_withinClosure
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (edge : GenerationEdge World Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (hE : ExpandedWithinClosure expanded closure)
    (hG : GenerationKindWithinRoles edge.kind roles) :
    BlockingConfigurationWithinClosure
      (blockingConfigurationAt B expanded edge closure)
      closure roles := by

  unfold BlockingConfigurationWithinClosure
    blockingConfigurationAt

  constructor
  · exact extendedTypeAt_withinClosure
      B expanded edge.predecessor closure hE
  · constructor
    · exact extendedTypeAt_withinClosure
        B expanded edge.generated closure hE
    · exact hG

/-- Lemma 16.
The blocking configuration associated with a generation
edge belongs to the finite enumeration of configurations,
provided that the corresponding invariants hold. -/
lemma blockingConfigurationAt_mem_allBlockingConfigurations
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (edge : GenerationEdge World Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (hE : ExpandedWithinClosure expanded closure)
    (hG : GenerationKindWithinRoles edge.kind roles) :
    blockingConfigurationAt B expanded edge closure ∈
      allBlockingConfigurations closure roles := by

  apply blockingConfiguration_mem_allBlockingConfigurations

  exact blockingConfigurationAt_withinClosure
    B expanded edge closure roles hE hG
