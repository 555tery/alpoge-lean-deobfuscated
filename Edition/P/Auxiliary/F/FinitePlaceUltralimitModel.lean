/- Reading edition
Matches finite-support product points with global place families to build the ultralimit
projection, proving existence of a bounded metric space model with compatible distance and
pairing limits for every integer sequence.
-/

module

public import P.Auxiliary.H.HeightFunctionalAndTruncationProperties
import P.Auxiliary.U.UltralimitConeAxioms
import P.Auxiliary.W.WeightedProductOfLocalCones
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone ProductConeConstruction
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

section WeightedStepFiberCompatibility
variable (u : ℕ → ℕ)
private abbrev productSpaceAt (i : ℕ) : admissibleDefect S.A := scaledGermValuation S.A (u i)

variable {S u}
private def matchesCoords (q : ∀ i, WeightedProductSpace S.A (u i)) (n : S.LocalSequence) : Prop := ∀ i ℓ, (q i).coord2 ℓ = n i ℓ.1

private theorem matchesCoords.scaled_dist_sq_eq {q q' : ∀ i, WeightedProductSpace S.A (u i)} {n n' :
    S.LocalSequence} (h : matchesCoords q n) (h' : matchesCoords q' n')
    (i : ℕ) : S.weightedDistSq u n n' i = (|1 / (S.lam i : ℝ)| * dist (q i) (q' i)) ^ 2 := by
  rw [FiltrationApproximation.abs_inv_lambda_mul, div_pow, WeightedProductSpace.dist_sq_eq_integral_shiftOverlap,
      weightedDistSq, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, h', logRatio]
  ring

private theorem matchesCoords.sum_log_div_eq {q : ∀ i, WeightedProductSpace S.A (u i)} {n : S.LocalSequence}
    (h : matchesCoords q n) (y : S.A.M.F) (i : ℕ) :
    (∑ ℓ ∈ supportFunction (u i), Real.log ℓ * (S.A.pl ℓ).b y (n i ℓ)) / (Real.log (u i) * (S.lam i : ℝ) ^ 2) =
      WeightedProductSpace.b y (q i) / (S.lam i : ℝ) ^ 2 := by
  rw [WeightedProductSpace.b, ← div_div, Finset.sum_div, ← Finset.sum_coe_sort]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [h, logRatio]
  ring

private theorem matchesCoords_base : matchesCoords (S := S) (u := u) (fun _ => .base_proof) fun _ _ => ImportedChain.o := fun _ _ => rfl

private theorem matchesCoords.admissible_of_volume_zero {q : FrameReduction S (S.productSpaceAt u)} {n :
    S.LocalSequence} (h : matchesCoords q.val n)
    (volume3 : ∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0) : S.IsBoundedVolumeZeroFamily u n := by
  obtain ⟨C, hC⟩ := q.bdd
  refine ⟨volume3, C ^ 2, hC.mono fun i hi => ?_⟩
  rw [h.scaled_dist_sq_eq matchesCoords_base]
  exact pow_le_pow_left₀ (by positivity) hi 2

private theorem IsBoundedVolumeZeroFamily.exists_matchesCoords {n : S.LocalSequence} (h :
    S.IsBoundedVolumeZeroFamily u n) : ∃ q : FrameReduction S (S.productSpaceAt u), matchesCoords q.val n := by
  obtain ⟨volume3, C, hC⟩ := h
  have coords : matchesCoords (u := u) (fun i => .mk (fun ℓ => n i ℓ.1) fun ℓ => volume3 i ℓ.1) n := fun _ _ => rfl
  refine ⟨⟨_, √C, hC.mono fun i hi => ?_⟩, coords⟩
  rw [coords.scaled_dist_sq_eq matchesCoords_base] at hi
  exact Real.le_sqrt_of_sq_le hi

open Classical in
private def toUltralimit (n : S.LocalSequence) : HasTaggedMatrixLimit S (S.productSpaceAt u) :=
  if h : S.IsBoundedVolumeZeroFamily u n then MetricUltralimit.mk h.exists_matchesCoords.choose else MetricUltralimit.mk
      FrameReduction.base_proof

private theorem matchesCoords.toUltralimit_eq {q : FrameReduction S (S.productSpaceAt u)} {n : S.LocalSequence}
    (h : matchesCoords q.val n) (hn : S.IsBoundedVolumeZeroFamily u n) :
    toUltralimit n = MetricUltralimit.mk q := by
  rw [toUltralimit, dite_eq_left hn]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => WeightedProductSpace.ext fun ℓ =>
      (hn.exists_matchesCoords.choose_spec i ℓ).trans (h i ℓ).symm)

private theorem exists_extension_volume_zero (q : ∀ i, WeightedProductSpace S.A (u i)) :
    ∃ n : S.LocalSequence, matchesCoords q n ∧ ∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0 := by
  classical
  refine ⟨fun i ℓ => if h : ℓ ∈ supportFunction (u i) then (q i).coord2 ⟨ℓ, h⟩ else ImportedChain.o,
    fun i ℓ => by simp only [dite_eq_left ℓ.2], fun i ℓ => ?_⟩
  dsimp only
  split_ifs with h
  exacts [(q i).height_coord ⟨ℓ, h⟩, (S.A.pl ℓ).height_origin]

private theorem ultralimit_is_coord_model (H : ∀ᶠ i in (R.U : Filter ℕ), (S.productSpaceAt u i).BoxEstimates) :
    PrimeWeightedRealization u (limitCone H) toUltralimit where
  surj p := by
    obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 p
    obtain ⟨n, h, volume3⟩ := exists_extension_volume_zero q.val
    exact ⟨n, h.admissible_of_volume_zero volume3, h.toUltralimit_eq (h.admissible_of_volume_zero volume3)⟩
  tendsto_dist_sq n n' hn hn' := by
    obtain ⟨q, h⟩ := hn.exists_matchesCoords
    obtain ⟨q', h'⟩ := hn'.exists_matchesCoords
    rw [h.toUltralimit_eq hn, h'.toUltralimit_eq hn']
    exact ((MetricUltralimit.tendsto_dist_ultraproduct q q').pow 2).congr fun i => (h.scaled_dist_sq_eq h' i).symm
  smulCompatible g n hn := by
    obtain ⟨q, h⟩ := hn.exists_matchesCoords
    have h' : matchesCoords (q.modularAction g).val fun i ℓ => g i • n i ℓ := fun i ℓ => congrArg (g i • ·) (h i ℓ)
    have hn' := h'.admissible_of_volume_zero fun i ℓ => (S.A.height_smul_origin_fixed ℓ (g i) _).1.trans (hn.1 i ℓ)
    refine ⟨hn', ?_⟩
    rw [h.toUltralimit_eq hn, h'.toUltralimit_eq hn']
    exact smul_mk2 g q
  nu_family_spec x y rep := by
    obtain ⟨-, b, e⟩ := rep
    have h : matchesCoords (projSeq H ⟨y, b⟩).val fun i ℓ => (S.A.pl ℓ).nu2 (((u i).factorization ℓ : ℝ≥0) • y i) :=
      fun _ _ => rfl
    have hn := h.admissible_of_volume_zero fun i ℓ => ((S.A.pl ℓ).center_properties _ 0).2.1
    refine ⟨hn, ?_⟩
    rw [h.toUltralimit_eq hn]
    exact (congrArg (limitProj H) e).trans (limitProj_mk H ⟨y, b⟩)
  weighted_sum_tendsto x y n rep hn := by
    obtain ⟨-, b, e⟩ := rep
    obtain ⟨q, h⟩ := hn.exists_matchesCoords
    rw [h.toUltralimit_eq hn]
    change Tendsto _ _ (𝓝 (limitPairing x.1 (MetricUltralimit.mk q)))
    rw [e]
    exact (tendsto_limitPairing H ⟨y, b⟩ q).congr fun i => (h.sum_log_div_eq (y i) i).symm
end WeightedStepFiberCompatibility

theorem exists_finite_place_model (u : ℕ → ℕ) :
    ∃ v : S.CATZeroModel, ∃ pt : S.LocalSequence → v.B, (Place2.fin u).withinBounds R → v.BoxEstimates ∧
        PrimeWeightedRealization u v pt := by
  by_cases h : (Place2.fin u).withinBounds R
  · have H : ∀ᶠ i in (R.U : Filter ℕ), (S.productSpaceAt u i).BoxEstimates := h.1.mono fun i hi => productData_valid S.A hi
    exact ⟨limitCone H, toUltralimit, fun _ => ⟨limitCone_valid H, ultralimit_is_coord_model H⟩⟩
  · let : CompleteCATZeroSpace PUnit := { exists_midpoint := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties2 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, busemannSlope := fun _ _ => 0 }, fun _ => ⟨⟩, fun h' => absurd h' h⟩
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
