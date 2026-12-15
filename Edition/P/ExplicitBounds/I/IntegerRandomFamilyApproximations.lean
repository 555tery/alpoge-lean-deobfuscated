/- Reading edition
Defines joint laws, total variation and disagreement bounds, coordinate transformations,
and modular approximations for families of integer random variables.
-/

import P.Auxiliary.M.ModularEquidistributionAndCouplings
import P.Auxiliary.T.TotalVariationToolsForLevels
import P.Auxiliary.L.LocalLawsAndBoxCouplings
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm

abbrev IntRandomVariable := SampleDomain → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def jointLaw (Z : σ → IntRandomVariable) : Measure (σ → ℤ) := pairConsistencyIndicator.map fun ω α => Z α ω

def ApproxProductUniform (Z : σ → IntRandomVariable) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ totalVariationDistance (jointLaw Z) (Measure.pi fun α => box_estimate_of_components (z α)) ≤ π

def ApproxUniform (X : IntRandomVariable) (x π : ℝ) : Prop := Loc X ∧
    totalVariationDistance (pairConsistencyIndicator.map X) (box_estimate_of_components x) ≤ π

def FamilyDisagreementBound (Z Z' : σ → IntRandomVariable) (π : ℝ) : Prop :=
  prob (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def ApproxUniformMod (Z : σ → IntRandomVariable) (Q : σ → ℕ) (π : ℝ) : Prop :=
  totalVariationDistance (pairConsistencyIndicator.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => uniformMod (Q α : ℤ)) ≤ π

def renameFamily (g : finiteRenamingGroup) (Z : σ → IntRandomVariable) : σ → IntRandomVariable := fun α => rename2 g (Z α)

def updateLinearCombination [DecidableEq σ] (Z : σ → IntRandomVariable) (α γ : σ) (β χ : ℤ) : σ → IntRandomVariable :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def SupportedProductUniform (V : τ → IntRandomVariable) (w : τ → ℝ) (I' : Finset CoordSlot) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set CoordSlot)) ∧ jointLaw V = Measure.pi fun β => box_estimate_of_components (w β)

def NondegenerateModApprox [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → IntRandomVariable) (E : σ → SampleDomain → ZMod q) (p : ℝ) :
    Prop :=
  Uniform2 (fun ω α => E α ω) ∧ prob (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ArithBounds
