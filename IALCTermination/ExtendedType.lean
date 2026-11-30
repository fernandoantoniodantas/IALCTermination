import IALCTermination.Formula
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Group.Basic
import Lean.Elab.Tactic.Omega

/-!
# Extended Types

This module defines the extended type of a tableau world.

An extended type consists of:

* The set of true formulas.
* The set of false formulas.
* The set of signed formulas marked as expanded.

The module establishes that admissible extended types
belong to a finite set whose cardinality is bounded by
2^(4n), where n is the cardinality of the closure.
-/

universe u

variable {Formula : Type u} [DecidableEq Formula]
variable {World : Type u} [DecidableEq World]


/-! ## Extended Type Definitions -/

/-- The set of true formulas at a given world,
restricted to the closure. -/
def trueFormulasAt
    (B : Branch World Formula)
    (w : World)
    (closure : Finset Formula) : Finset Formula :=
  closure.filter fun α =>
    { sign := Sign.T, world := w, formula := α } ∈ B


/-- The set of false formulas at a given world,
restricted to the closure. -/
def falseFormulasAt
    (B : Branch World Formula)
    (w : World)
    (closure : Finset Formula) : Finset Formula :=
  closure.filter fun α =>
    { sign := Sign.F, world := w, formula := α } ∈ B


/-- The set of signed formulas marked as expanded
at a given world. -/
def expandedFormulasAt
    (expanded : Expanded World Formula)
    (w : World) : Finset (Sign × Formula) :=
  (expanded.filter fun sf => sf.world = w).image
    (fun sf => (sf.sign, sf.formula))


/-- The extended type of a tableau world. -/
structure ExtendedType (Formula : Type u) where
  truePart  : Finset Formula
  falsePart : Finset Formula
  expanded  : Finset (Sign × Formula)
  deriving DecidableEq


/-- Constructs the extended type associated with
a world in a tableau branch. -/
def extendedTypeAt
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (w : World)
    (closure : Finset Formula) : ExtendedType Formula :=
  {
    truePart := trueFormulasAt B w closure
    falsePart := falseFormulasAt B w closure
    expanded := expandedFormulasAt expanded w
  }


/-! ## Closure Properties -/

/-- Lemma 1.
The true formulas at a world are contained
in the closure. -/
lemma trueFormulasAt_subset
    (B : Branch World Formula)
    (w : World)
    (closure : Finset Formula) :
    trueFormulasAt B w closure ⊆ closure := by
  unfold trueFormulasAt
  exact Finset.filter_subset _ _


/-- Lemma 2.
The false formulas at a world are contained
in the closure. -/
lemma falseFormulasAt_subset
    (B : Branch World Formula)
    (w : World)
    (closure : Finset Formula) :
    falseFormulasAt B w closure ⊆ closure := by
  unfold falseFormulasAt
  exact Finset.filter_subset _ _


/-- Every formula marked as expanded belongs
to the closure. -/
def ExpandedWithinClosure
    (expanded : Expanded World Formula)
    (closure : Finset Formula) : Prop :=
  ∀ sf ∈ expanded, sf.formula ∈ closure


/-- Lemma 3.
Under the closure invariant, expanded formulas
at a world belong to the signed closure. -/
lemma expandedFormulasAt_subset
    (expanded : Expanded World Formula)
    (w : World)
    (closure : Finset Formula)
    (h : ExpandedWithinClosure expanded closure) :
    expandedFormulasAt expanded w ⊆
      ({Sign.T, Sign.F} : Finset Sign).product closure := by
  intro p hp
  unfold expandedFormulasAt at hp
  obtain ⟨sf, hsf, rfl⟩ := Finset.mem_image.mp hp
  have hm := (Finset.mem_filter.mp hsf).1
  apply Finset.mem_product.mpr
  constructor
  · cases sf.sign <;> simp
  · exact h sf hm


/-- An extended type is admissible with respect
to the closure when all its components satisfy
the corresponding closure conditions. -/
def ExtendedTypeWithinClosure
    (et : ExtendedType Formula)
    (closure : Finset Formula) : Prop :=
  et.truePart ⊆ closure ∧
  et.falsePart ⊆ closure ∧
  et.expanded ⊆
    ({Sign.T, Sign.F} : Finset Sign).product closure


/-- Lemma 4.
The extended type associated with a tableau world
satisfies the closure conditions whenever the
expansion history satisfies the closure invariant. -/
lemma extendedTypeAt_withinClosure
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (w : World)
    (closure : Finset Formula)
    (h : ExpandedWithinClosure expanded closure) :
    ExtendedTypeWithinClosure
      (extendedTypeAt B expanded w closure) closure := by
  unfold ExtendedTypeWithinClosure extendedTypeAt
  constructor
  · exact trueFormulasAt_subset B w closure
  · constructor
    · exact falseFormulasAt_subset B w closure
    · exact expandedFormulasAt_subset expanded w closure h


/-! ## Finite Enumeration of Extended Types -/

/-- Enumerates all extended types whose components
are contained in the corresponding finite sets.

This enumeration does not impose consistency
between the true and false components. -/
def allExtendedTypes
    (closure : Finset Formula) :
    Finset (ExtendedType Formula) :=
  ((closure.powerset.product closure.powerset).product
    (({Sign.T, Sign.F} : Finset Sign).product closure).powerset).image
      (fun p =>
        {
          truePart := p.1.1
          falsePart := p.1.2
          expanded := p.2
        })


/-- Lemma 5.
Every extended type satisfying the closure conditions
belongs to the finite enumeration of extended types. -/
lemma extendedType_mem_allExtendedTypes
    (et : ExtendedType Formula)
    (closure : Finset Formula)
    (h : ExtendedTypeWithinClosure et closure) :
    et ∈ allExtendedTypes closure := by
  unfold ExtendedTypeWithinClosure at h
  obtain ⟨hT, hF, hE⟩ := h
  unfold allExtendedTypes
  apply Finset.mem_image.mpr
  refine ⟨((et.truePart, et.falsePart), et.expanded), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_powerset.mpr hT
      · exact Finset.mem_powerset.mpr hF
    · exact Finset.mem_powerset.mpr hE
  · cases et
    rfl


/-- Lemma 6.
The extended type associated with a tableau world
belongs to the finite enumeration, provided that
the expansion history satisfies the closure invariant. -/
lemma extendedTypeAt_mem_allExtendedTypes
    (B : Branch World Formula)
    (expanded : Expanded World Formula)
    (w : World)
    (closure : Finset Formula)
    (h : ExpandedWithinClosure expanded closure) :
    extendedTypeAt B expanded w closure ∈
      allExtendedTypes closure := by
  apply extendedType_mem_allExtendedTypes
  exact extendedTypeAt_withinClosure B expanded w closure h


/-! ## Cardinality Bound -/

/-- Lemma 7.
The number of extended types is bounded by 2^(4n),
where n is the cardinality of the closure. -/
lemma allExtendedTypes_card_le
    (closure : Finset Formula) :
    (allExtendedTypes closure).card ≤
      2 ^ (4 * closure.card) := by

  have hs : ({Sign.T, Sign.F} : Finset Sign).card = 2 := by
    decide

  have hc :
      ((closure.powerset.product closure.powerset).product
        (({Sign.T, Sign.F} : Finset Sign).product closure).powerset).card =
        2 ^ (4 * closure.card) := by

    change
      ((closure.powerset ×ˢ closure.powerset) ×ˢ
        (({Sign.T, Sign.F} : Finset Sign) ×ˢ closure).powerset).card =
        2 ^ (4 * closure.card)

    simp only [Finset.card_product, Finset.card_powerset, hs]

    rw [← pow_add, ← pow_add]

    have he :
        closure.card + closure.card + 2 * closure.card =
          4 * closure.card := by
      omega

    rw [he]

  unfold allExtendedTypes
  apply le_trans Finset.card_image_le
  exact le_of_eq hc
