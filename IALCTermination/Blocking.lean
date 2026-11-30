import IALCTermination.ExtendedType

/-!
# Pairwise Blocking Configurations

This module defines the configurations used in
pairwise ancestor blocking for the iALC tableau.

A blocking configuration consists of:

* The extended type of the generating predecessor.
* The extended type of the generated world.
* The kind of generation edge.

The module establishes a finite enumeration of
admissible blocking configurations and proves
the cardinality bound:

  2^(8n) * (m + 1)

where n is the cardinality of the closure and
m is the number of role symbols.
-/

universe u

variable {Formula : Type u} [DecidableEq Formula]
variable {Role : Type u} [DecidableEq Role]


/-! ## Generation Kinds -/

/-- A generation edge is either a refinement edge
or an edge associated with a role symbol. -/
inductive GenerationKind (Role : Type u) where
  | refinement
  | role (r : Role)
  deriving DecidableEq


/-- Enumerates all generation kinds associated
with a finite set of role symbols. -/
def allGenerationKinds
    (roles : Finset Role) : Finset (GenerationKind Role) :=
  insert GenerationKind.refinement
    (roles.image GenerationKind.role)


/-- Lemma 8.
The number of generation kinds is bounded by
the number of role symbols plus one. -/
lemma allGenerationKinds_card_le
    (roles : Finset Role) :
    (allGenerationKinds roles).card ≤ roles.card + 1 := by
  unfold allGenerationKinds
  calc
    _ ≤ (roles.image GenerationKind.role).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ roles.card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1


/-! ## Blocking Configurations -/

/-- A pairwise blocking configuration records
the extended types of the predecessor and the
generated world, together with the generation kind. -/
structure BlockingConfiguration
    (Formula Role : Type u) where
  predecessorType : ExtendedType Formula
  generatedType   : ExtendedType Formula
  generationKind  : GenerationKind Role
  deriving DecidableEq


/-- Enumerates all blocking configurations formed
from the finite sets of extended types and
generation kinds. -/
def allBlockingConfigurations
    (closure : Finset Formula)
    (roles : Finset Role) :
    Finset (BlockingConfiguration Formula Role) :=
  ((allExtendedTypes closure).product
    (allExtendedTypes closure)).product
      (allGenerationKinds roles) |>.image
        (fun p =>
          {
            predecessorType := p.1.1
            generatedType   := p.1.2
            generationKind  := p.2
          })


/-! ## Admissibility Properties -/

/-- A generation kind is admissible when it is
a refinement edge or its role symbol belongs
to the given finite set of roles. -/
def GenerationKindWithinRoles
    (kind : GenerationKind Role)
    (roles : Finset Role) : Prop :=
  match kind with
  | .refinement => True
  | .role r => r ∈ roles


/-- Lemma 9.
Every admissible generation kind belongs to
the finite enumeration of generation kinds. -/
lemma generationKind_mem_allGenerationKinds
    (kind : GenerationKind Role)
    (roles : Finset Role)
    (h : GenerationKindWithinRoles kind roles) :
    kind ∈ allGenerationKinds roles := by
  cases kind with
  | refinement =>
    unfold allGenerationKinds
    exact Finset.mem_insert_self _ _
  | role r =>
    have hr : r ∈ roles := h
    unfold allGenerationKinds
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨r, hr, rfl⟩


/-- A blocking configuration is admissible when
both extended types satisfy the closure conditions
and the generation kind is admissible with respect
to the finite set of role symbols. -/
def BlockingConfigurationWithinClosure
    (cfg : BlockingConfiguration Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role) : Prop :=
  ExtendedTypeWithinClosure cfg.predecessorType closure ∧
  ExtendedTypeWithinClosure cfg.generatedType closure ∧
  GenerationKindWithinRoles cfg.generationKind roles


/-- Lemma 10.
Every admissible blocking configuration belongs
to the finite enumeration of blocking configurations. -/
lemma blockingConfiguration_mem_allBlockingConfigurations
    (cfg : BlockingConfiguration Formula Role)
    (closure : Finset Formula)
    (roles : Finset Role)
    (h : BlockingConfigurationWithinClosure cfg closure roles) :
    cfg ∈ allBlockingConfigurations closure roles := by
  unfold BlockingConfigurationWithinClosure at h
  obtain ⟨hP, hV, hG⟩ := h

  unfold allBlockingConfigurations
  apply Finset.mem_image.mpr

  refine ⟨((cfg.predecessorType, cfg.generatedType),
    cfg.generationKind), ?_, ?_⟩

  · apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact extendedType_mem_allExtendedTypes
          cfg.predecessorType closure hP
      · exact extendedType_mem_allExtendedTypes
          cfg.generatedType closure hV
    · exact generationKind_mem_allGenerationKinds
        cfg.generationKind roles hG

  · cases cfg
    rfl


/-! ## Cardinality Bound -/

/-- Lemma 11.
The number of blocking configurations is bounded
by 2^(8n) * (m + 1), where n is the cardinality
of the closure and m is the number of role symbols. -/
lemma allBlockingConfigurations_card_le
    (closure : Finset Formula)
    (roles : Finset Role) :
    (allBlockingConfigurations closure roles).card ≤
      2 ^ (8 * closure.card) * (roles.card + 1) := by

  have hT := allExtendedTypes_card_le closure
  have hG := allGenerationKinds_card_le roles

  have hc :
      (((allExtendedTypes closure).product
        (allExtendedTypes closure)).product
        (allGenerationKinds roles)).card ≤
        2 ^ (8 * closure.card) * (roles.card + 1) := by

    change
      (((allExtendedTypes closure) ×ˢ
        (allExtendedTypes closure)) ×ˢ
        (allGenerationKinds roles)).card ≤
        2 ^ (8 * closure.card) * (roles.card + 1)

    simp only [Finset.card_product]

    calc
      _ ≤ (2 ^ (4 * closure.card) *
          2 ^ (4 * closure.card)) *
          (roles.card + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hT hT) hG

      _ = 2 ^ (8 * closure.card) *
          (roles.card + 1) := by
        rw [← pow_add]
        have he : 4 * closure.card + 4 * closure.card =
            8 * closure.card := by
          omega
        rw [he]

  unfold allBlockingConfigurations
  apply le_trans Finset.card_image_le
  exact hc
