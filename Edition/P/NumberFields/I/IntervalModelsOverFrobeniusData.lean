/- Reading edition
Defines when an interval dimension model lies over Frobenius data and formulates its
existence under compatible Witt frame and parameter hypotheses.
-/

import P.NumberFields.A.AdmissibleRescalingClass
import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm NumberField
open ArithmeticCore.E (FrobeniusData ParameterSet ContainsSpecialLinear2 hWMeasurable combinedParameterBound)

variable {A : LocalExpansionData} {n : ℕ}
structure Over (S₀ : FrobeniusData A.d₀ n) (S : IntervalDimensionModel A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * logRootDiscriminant A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.logP2 = S₀.logP2 ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.depth5 = S₀.depth5 ∧
      S.Db = S₀.Db ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def IntervalModelExistenceOverFrobenius : Prop := ∀ {A : LocalExpansionData} {n : ℕ} (S₀ : FrobeniusData A.d₀ n)
    (ξ : ∀ P : Nat.Primes, WittFrameCombination (p := P) (A.A₀.res P) n),
  BoxEstimates A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, AuxiliaryEstimates (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : IntervalDimensionModel A n,
      Over S₀ S

end ArithmeticCore.NumberFields.SlopeEstimates
