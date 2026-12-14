
import IALCTermination.TableauState

/-!
# Monotonicity of Tableau States

This module defines the extension relation between
tableau states and establishes the monotonicity
properties required for the termination proof.
-/

universe u

variable {World Formula Role : Type u}

/-- A tableau state extends another state if all
    previously introduced information is preserved. -/
def StateExtends
    (S₁ S₂ : TableauState World Formula Role) : Prop :=
  S₁.worlds ⊆ S₂.worlds ∧
  S₁.branch ⊆ S₂.branch ∧
  S₁.expanded ⊆ S₂.expanded ∧
  S₁.generation ⊆ S₂.generation ∧
  S₁.refinement ⊆ S₂.refinement ∧
  S₁.roleEdges ⊆ S₂.roleEdges



-- Lemma 31
lemma trueFormulasAt_mono
    [DecidableEq World] [DecidableEq Formula]
    (S₁ S₂ : TableauState World Formula Role)
    (w : World)
    (closure : Finset Formula)
    (h : StateExtends S₁ S₂) :
    trueFormulasAt S₁.branch w closure ⊆
      trueFormulasAt S₂.branch w closure := by
  unfold StateExtends at h
  unfold trueFormulasAt
  intro α hα
  obtain ⟨hClosure, hBranch⟩ := Finset.mem_filter.mp hα
  exact Finset.mem_filter.mpr ⟨hClosure, h.2.1 hBranch⟩
