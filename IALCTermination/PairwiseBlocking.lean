
import IALCTermination.Generation

/-!
# Pairwise Ancestor Blocking

This module formalizes the pairwise ancestor
blocking condition for tableau generation edges.
-/

universe u

variable {World Formula Role : Type u}
variable [DecidableEq World]
variable [DecidableEq Formula]



/-! ## Pairwise Blocking -/

/-- A candidate generation edge is blocked by an
existing ancestor edge when their blocking
configurations coincide and the generated world
of the existing edge is an ancestor of the
candidate predecessor. -/
def PairwiseBlocks
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula) : Prop :=
  blocker ∈ G ∧
  GenerationAncestor G
    blocker.generated candidate.predecessor ∧
  blockingConfigurationAt B expanded blocker closure =
    blockingConfigurationAt B expanded candidate closure


/-! ## Fundamental Properties -/

/-- Lemma 17.
Pairwise blocking implies the required
ancestor relation. -/
lemma pairwiseBlocks_implies_ancestor
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (h : PairwiseBlocks
      B expanded G blocker candidate closure) :
    GenerationAncestor G
      blocker.generated candidate.predecessor := by
  exact h.2.1


/-- Lemma 18.
Pairwise blocking implies equality between
the corresponding blocking configurations. -/
lemma pairwiseBlocks_implies_sameConfiguration
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (h : PairwiseBlocks
      B expanded G blocker candidate closure) :
    blockingConfigurationAt B expanded blocker closure =
      blockingConfigurationAt B expanded candidate closure := by
  exact h.2.2

/-- Lemma 19.
Pairwise blocking implies equality between
the extended types of the predecessors. -/
lemma pairwiseBlocks_implies_samePredecessorType
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (h : PairwiseBlocks
      B expanded G blocker candidate closure) :
    extendedTypeAt B expanded blocker.predecessor closure =
      extendedTypeAt B expanded candidate.predecessor closure := by
  exact congrArg BlockingConfiguration.predecessorType h.2.2

/-- Lemma 20.
Pairwise blocking implies equality between
the extended types of the generated worlds. -/
lemma pairwiseBlocks_implies_sameGeneratedType
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (h : PairwiseBlocks
      B expanded G blocker candidate closure) :
    extendedTypeAt B expanded blocker.generated closure =
      extendedTypeAt B expanded candidate.generated closure := by
  exact congrArg BlockingConfiguration.generatedType h.2.2

/-- Lemma 21.
Pairwise blocking implies equality between
the generation kinds of the two edges. -/
lemma pairwiseBlocks_implies_sameGenerationKind
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (h : PairwiseBlocks
      B expanded G blocker candidate closure) :
    blocker.kind = candidate.kind := by
  exact congrArg BlockingConfiguration.generationKind h.2.2


/-- Lemma 22.
The explicit pairwise ancestor blocking conditions
imply the compact blocking predicate. -/
lemma pairwiseBlocks_of_conditions
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula)
    (hMem : blocker ∈ G)
    (hAnc : GenerationAncestor G
      blocker.generated candidate.predecessor)
    (hP :
      extendedTypeAt B expanded blocker.predecessor closure =
      extendedTypeAt B expanded candidate.predecessor closure)
    (hV :
      extendedTypeAt B expanded blocker.generated closure =
      extendedTypeAt B expanded candidate.generated closure)
    (hK : blocker.kind = candidate.kind) :
    PairwiseBlocks B expanded G blocker candidate closure := by
  unfold PairwiseBlocks
  refine ⟨hMem, hAnc, ?_⟩
  unfold blockingConfigurationAt
  rw [hP, hV, hK]

/-- Lemma 23.
The compact pairwise blocking predicate is logically
equivalent to the explicit blocking conditions. -/
lemma pairwiseBlocks_iff_conditions
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (G : GenerationGraph World Role)
    (blocker candidate : GenerationEdge World Role)
    (closure : Finset Formula) :
    PairwiseBlocks B expanded G blocker candidate closure ↔
      blocker ∈ G ∧
      GenerationAncestor G
        blocker.generated candidate.predecessor ∧
      extendedTypeAt B expanded blocker.predecessor closure =
        extendedTypeAt B expanded candidate.predecessor closure ∧
      extendedTypeAt B expanded blocker.generated closure =
        extendedTypeAt B expanded candidate.generated closure ∧
      blocker.kind = candidate.kind := by

  constructor

  · intro h
    exact ⟨
      h.1,
      pairwiseBlocks_implies_ancestor
        B expanded G blocker candidate closure h,
      pairwiseBlocks_implies_samePredecessorType
        B expanded G blocker candidate closure h,
      pairwiseBlocks_implies_sameGeneratedType
        B expanded G blocker candidate closure h,
      pairwiseBlocks_implies_sameGenerationKind
        B expanded G blocker candidate closure h
    ⟩

  · intro h
    obtain ⟨hMem, hAnc, hP, hV, hK⟩ := h
    exact pairwiseBlocks_of_conditions
      B expanded G blocker candidate closure
      hMem hAnc hP hV hK
