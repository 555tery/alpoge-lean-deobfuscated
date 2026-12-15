/- Reading edition
Uses a weighted Euclidean embedding and fractional ideal bases to approximate arbitrary
mixed-space points with explicit error bounds at every infinite place.
-/

import P.NumberFields.L.LatticeApproximationFromDualMinimum
import P.NumberFields.W.WeightedEmbeddingDualLatticeBound

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def weightedEuclideanMap (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma normAtPlace_le_weight_mul_norm {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖weightedEuclideanMap N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(weightedEuclideanMap N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [weightedEuclideanMap, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(weightedEuclideanMap N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖weightedEuclideanMap N x‖ := WithLp.norm_fst_le (x := weightedEuclideanMap N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(weightedEuclideanMap N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [weightedEuclideanMap, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(weightedEuclideanMap N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖weightedEuclideanMap N x‖ := WithLp.norm_snd_le (x := weightedEuclideanMap N x)

private lemma card_ideal_basis_eq_degree (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def indexedIdealBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (card_ideal_basis_eq_degree I))

private lemma exp_neg_fieldConstant_le_root {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-logRootDiscriminant F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-logRootDiscriminant F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, logRootDiscriminant]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem unit_ideal_weighted_approximation (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ idealApproximationConstant F * N w := by
  set d := finrank ℚ F
  set l := logRootDiscriminant F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ weightedMixedEmbedding F N (indexedIdealBasis I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have hSqrtDPos : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    weightedMixedEmbedding_independent F N (fun w ↦ (hN w).ne') _ (indexedIdealBasis I).linearIndependent
  have hSpanRangeEqMap : span ℤ (Set.range b) =
      (span ℤ (Set.range (indexedIdealBasis I))).map (weightedMixedEmbedding F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : weightedMixedEmbedding F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hSpanRangeEqMap]
    refine mem_map_of_mem ?_
    rw [indexedIdealBasis, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → isTraceFreeDualVector (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 hAvoid8
    have hSpanImageAtY : isTraceFreeDualVector (span ℤ (weightedMixedEmbedding F N '' (I : Set F))) y :=
      fun z hz ↦ hAvoid8 z (span_le.mpr hsub hz)
    have key := dual_ideal_lattice_norm_lower_bound F I (Units.ne_zero I) N hN y hy0 hSpanImageAtY
    have hNormEstimate := exp_neg_fieldConstant_le_root (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left hNormEstimate hSqrtDPos.le
  have hx : weightedEuclideanMap N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, hVMemSpan, hxv⟩ := lattice_approx_of_dual_bound _ hli ρ hρ _ hx
  rw [hSpanRangeEqMap] at hVMemSpan
  obtain ⟨z, hz, rfl⟩ := hVMemSpan
  rw [indexedIdealBasis, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have hEmbeddingErrorLe : ‖weightedEuclideanMap N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ idealApproximationConstant F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [idealApproximationConstant]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖weightedEuclideanMap N (x - mixedEmbedding F z)‖ :=
        normAtPlace_le_weight_mul_norm hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left hEmbeddingErrorLe hw.le
    _ ≤ idealApproximationConstant F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem fractional_ideal_approximation : fractionalIdealApproximation := by
  intro F _ _ I N hI hN hnorm x
  exact unit_ideal_weighted_approximation (Units.mk0 I hI) hN hnorm x

end ArithmeticCore.NumberFields
