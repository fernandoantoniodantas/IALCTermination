import Mathlib.Data.Finset.Basic

universe u

variable {Formula : Type u} [DecidableEq Formula]
variable {World : Type u} [DecidableEq World]
variable (closure : Finset Formula)

inductive Sign where
  | T
  | F
deriving DecidableEq

structure SignedFormula (World Formula : Type u) where
  sign : Sign
  world : World
  formula : Formula
  deriving DecidableEq

abbrev Branch (World Formula : Type u) :=
  Finset (SignedFormula World Formula)

abbrev Expanded (World Formula : Type u) :=
  Finset (SignedFormula World Formula)
