/- Reading edition
Relates prime-indexed and reference values on paired adapted paths and identifies growth
of saturated upper-ray spans with dimensions of corresponding filtration column spans.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditions
import P.Auxiliary.U.UpperRayGrowthAndDimension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

theorem tower_value_eq_hinge {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsAdapted2 (Z.Δ ℓ)) {x x' :
    PartitionPath CoordSlot} (hx : x.IsAdapted2)
    (hx' : x'.IsAdapted2) (ϑ : ℝ) : Z.Δ ℓ (Scheme2.pair2 x x' ϑ) = Z.J (Scheme2.pair2 x x' ϑ) := by
  rcases le_total 0 ϑ with hThetaSign | hThetaSign
  · exact SchemeComparison.delta_pair_eq_J_of_nonneg Z hℓ R hx hx' hThetaSign
  · rw [SchemeComparison.pair_swap_neg_shift (Z.model.transfer_prime_family_laws.additionLawsExistIff ℓ hℓ) hx hx',
      SchemeComparison.pair_swap_neg_shift Z.model.additionLawsExistIff hx hx',
      SchemeComparison.delta_pair_eq_J_of_nonneg Z hℓ R hx' hx (neg_nonneg.2 hThetaSign)]
theorem adapted_delta_condition_of_realization {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsAdapted2 (Z.Δ ℓ)) :
    SatisfiesHingeLaw PartitionPath.IsAdapted2 (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.tower_value_eq_hinge hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
theorem upperRay_span_growth_eq_columnSpan_dim {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization PartitionPath.IsAdapted2 (Z.Δ ℓ))
    {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (x : κ → PartitionPath CoordSlot) (b : κ → ℝ) (hx : ∀ i, (x i).IsAdapted2) :
    R.T.growthRate (R.T.hom_isSaturated (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun i => R.upperRay (x i) (b i))) =
      FiniteRankModel.size2 (columnSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [SchemeComparison.upperRayGrowthProfile, SchemeComparison.columnSpanProfile, zero_add,
      columnSpan_eq_span_cast] using SchemeComparison.growthProfile_zero_eq_dimProfile_zero Z hℓ R
      (Z.adapted_delta_condition_of_realization hℓ R) v hx b

end Full2

end AuxiliaryTheory
