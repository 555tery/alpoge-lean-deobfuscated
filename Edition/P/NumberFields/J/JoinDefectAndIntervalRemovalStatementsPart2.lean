/- Reading edition
Defines the index weight and local height inequalities, summability of logarithmically
weighted join defects, and an integral identity for removing an interval of filtration
steps.
-/

import P.NumberFields.L.LocalFiltrationAndBusemannEstimatesPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def IndexWeightJoinMeetBound : Prop :=
  ∀ (A : LocalExpansionData) (S S' : A.M.Sub Unit), A.Generated S → A.Generated S' →
    A.indexWeight S + A.indexWeight S' + A.B.joinDefect S S' - 4 ≤ A.indexWeight (S ⊔ S') + A.indexWeight (S ⊓ S')

def WeightedJoinDefectSummability : Prop :=
  ∀ (A : LocalExpansionData) (S S' : A.M.Sub Unit), A.Generated S → A.Generated S' →
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.localJoinDefect ℓ S S'

def LocalHeightJoinMeetBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (S S' : A.M.Sub Unit) (n : A.X q), A.Generated S → A.Generated S' →
    A.B.localHeight q S n + A.B.localHeight q S' n - A.B.localJoinDefect q S S' ≤ A.B.localHeight q (S ⊔ S') n +
        A.B.localHeight q (S ⊓ S') n

def IntervalRemovalIntegralIdentity : Prop :=
  ∀ (A : LocalExpansionData) (y : A.M.F) (R : ℕ), LocalModels.IsIntegerStep y R → ∀ (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit →
      ℝ), χ ⊥ = 0 → χ ⊤ = 0 →
    ∫ c, χ (y.step c) = (∫ c, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
