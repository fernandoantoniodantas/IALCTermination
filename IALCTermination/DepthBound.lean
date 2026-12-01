
import IALCTermination.Invariants
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Depth Bound

This module formalizes the combinatorial bound
on generation paths used in Theorem 6.7.
-/

universe u

variable {Formula Role : Type u}
variable [DecidableEq Formula]
variable [DecidableEq Role]

/-- Lemma 27.
A finite collection of distinct blocking configurations
cannot exceed the total number of possible configurations. -/
lemma distinctConfigurations_card_le
    (configs : Finset (BlockingConfiguration Formula Role))
    (closure : Finset Formula)
    (roles : Finset Role)
    (h : configs ⊆ allBlockingConfigurations closure roles) :
    configs.card ≤
      2 ^ (8 * closure.card) * (roles.card + 1) := by

  calc
    configs.card ≤
        (allBlockingConfigurations closure roles).card :=
      Finset.card_le_card h

    _ ≤ 2 ^ (8 * closure.card) * (roles.card + 1) :=
      allBlockingConfigurations_card_le closure roles

/-- Lemma 28.
A generation path with distinct admissible blocking
configurations has bounded length. -/
lemma generationPath_length_le
    (m : Nat)
    (cfg : Fin m → BlockingConfiguration Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (hInjective : Function.Injective cfg)
    (hMem : ∀ i, cfg i ∈
      allBlockingConfigurations closure roles) :
    m ≤ 2 ^ (8 * closure.card) * (roles.card + 1) := by

  classical

  let configs := Finset.univ.image cfg

  have hCard : configs.card = m := by
    dsimp [configs]
    rw [Finset.card_image_of_injective _ hInjective]
    exact Fintype.card_fin m

  have hSubset :
      configs ⊆ allBlockingConfigurations closure roles := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hMem i

  rw [← hCard]

  exact distinctConfigurations_card_le
    configs closure roles hSubset

/-- Lemma 29.
A generation path exceeding the configuration bound
must contain two equal blocking configurations
at distinct ordered positions. -/
lemma repeatedConfiguration_of_length_gt
    (m : Nat)
    (cfg : Fin m → BlockingConfiguration Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (hMem : ∀ i, cfg i ∈
      allBlockingConfigurations closure roles)
    (hLength :
      2 ^ (8 * closure.card) * (roles.card + 1) < m) :
    ∃ i j : Fin m, i < j ∧ cfg i = cfg j := by

  classical

  by_contra h

  have hInjective : Function.Injective cfg := by
    intro i j hEq
    rcases lt_trichotomy i j with hLt | hSame | hGt
    · exact False.elim (h ⟨i, j, hLt, hEq⟩)
    · exact hSame
    · exact False.elim (h ⟨j, i, hGt, hEq.symm⟩)

  have hBound :=
    generationPath_length_le
      m cfg closure roles hInjective hMem

  exact (Nat.not_lt_of_ge hBound) hLength


section

variable {World : Type u}
variable [DecidableEq World]

/-- Lemma 30.
Equal configurations at ordered ancestral positions
satisfy the pairwise blocking condition. -/
lemma repeatedConfiguration_implies_blocking
    (S : TableauState World Formula Role)
    (closure : Finset Formula)
    (earlier later : GenerationEdge World Role)
    (hEarlier : earlier ∈ S.generation)
    (hAncestor :
      GenerationAncestor S.generation
        earlier.generated later.predecessor)
    (hEq :
      blockingConfigurationAt
        S.branch S.expanded earlier closure =
      blockingConfigurationAt
        S.branch S.expanded later closure) :
    PairwiseBlocks
      S.branch S.expanded S.generation
      earlier later closure := by

  exact ⟨hEarlier, hAncestor, hEq⟩

end
