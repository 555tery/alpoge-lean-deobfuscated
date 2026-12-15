/- Reading edition
Selects finite and infinite stage factors, verifies their respective specifications and
box estimates, and defines an infinite-stage pairing scaled by a logarithmic ratio.
-/

module

public import P.Auxiliary.F.FinitePlaceUltralimitModel
public import P.Auxiliary.I.InfiniteDepthConeExistence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
def stageFactor : Place2 → S.CATZeroModel
  | .fin u => (S.exists_finite_place_model u).choose
  | .inf u => (S.exists_inf_coneData u).choose
def point2 (u : ℕ → ℕ) : S.LocalSequence → (S.stageFactor (.fin u)).B := (S.exists_finite_place_model u).choose_spec.choose
theorem finite_stage_factor_spec {u} (h : (Place2.fin u).withinBounds R) : PrimeWeightedRealization u
    (S.stageFactor (.fin u)) (S.point2 u) :=
  ((S.exists_finite_place_model u).choose_spec.choose_spec h).2
theorem infinite_stage_factor_spec {u} (h : (Place2.inf u).withinBounds R) : LaurentAndBoxEstimates u
    (S.stageFactor (.inf u)) := ((S.exists_inf_coneData u).choose_spec h).2
theorem additionLawsExistIff : ∀ {𝔭 : Place2}, 𝔭.withinBounds R → (S.stageFactor 𝔭).BoxEstimates
  | .fin u, h => ((S.exists_finite_place_model u).choose_spec.choose_spec h).1
  | .inf u, h => ((S.exists_inf_coneData u).choose_spec h).1
def u₀ (R : GrowthScale) (i : ℕ) : ℕ := ⌈Real.exp (R.J i)⌉₊
def logRatioPairing (a c : ℕ → ℕ) (y z : S.X) : ℝ := (S.stageFactor (.inf (u₀ R))).busemannSlope y
  ((S.stageFactor (.inf (u₀ R))).ν ((R.budget fun i => Real.log (c i / a i)).toNNReal • z))
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
