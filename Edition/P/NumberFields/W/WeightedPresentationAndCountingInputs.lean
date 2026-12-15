/- Reading edition
Assembles a weighted presentation from its hypotheses and establishes counting estimates
for algebraic integers, ideals and trace approximations, together with integer kernel
duality.
-/

import P.NumberFields.A.ArithmeticPresentationAndJetLiftingInputs
import P.NumberFields.F.FractionalIdealLatticeApproximation
import P.NumberFields.C.CodifferentBoundsAndKernelLattices

namespace ArithmeticCore.NumberFields

structure WeightedPresentationInputs : Prop where
  code : boundedTraceFrameStatement
  auxiliaryNumerator2 : traceDualMultiplierStatement
  denominator : SimultaneousIntegralApproximation
  finite : boundedResidueLiftStatement
  infinite : boundedFrameDecompositionStatement
  kernel : integerKernelApproximationStatement
  jacobianMatrix : boundedPresentationReduction
  dual_final_assembly : weightedPolynomialEstimates
  extend : translatedPresentationExtension
  value : weightedValueLiftStatement
  generators : boundedKernelGeneratorsReduction
  not_dvd_different_of_not_mem : differentLinearLiftReduction
  conductor : scaledJetSurjectivityStatement
  maximal : maximalIdealGeneratorsStatement
  base17 : localKernelGeneratorsReduction
  power : taylorVanishingReduction
  symbol : leadingJetLiftReduction
  germs : approximateJetLiftReduction
  jets : exactJetLiftReduction
  integral3 : distinguishedCoordinateStatement
  normal : boundedShearExistenceStatement
  inverse : shearInverseStatement
  parameter : smallCoordinateSolutionStatement
  small : boundedRepresentativesReduction
  monomial : representativeCoefficientsStatement
  shift : boundedTaylorShiftReduction
  order : monomialRankingAndCountStatement
  flag : taylorShiftFlagReduction
  construct_replicated_shift_flag : repeatedVariableShiftFlagStatement
  presentation : shiftedPresentationReduction
  data : weightedPresentationReduction

theorem weighted_presentation_of_inputs (h : WeightedPresentationInputs) : weightedPresentationStatement :=
  have not_dvd_different_of_not_mem := h.not_dvd_different_of_not_mem h.dual_final_assembly h.value
  h.data (h.presentation (h.jacobianMatrix h.code h.auxiliaryNumerator2 h.denominator h.finite h.infinite h.kernel)
      h.code h.extend) h.value
    not_dvd_different_of_not_mem h.integral3
    (h.flag h.conductor
      (h.jets h.dual_final_assembly (h.symbol h.dual_final_assembly h.value (h.generators h.dual_final_assembly h.value) not_dvd_different_of_not_mem
        (h.power (h.base17 h.maximal))) (h.germs h.dual_final_assembly))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.construct_replicated_shift_flag

end ArithmeticCore.NumberFields

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

variable {F : Type} [Field F] [NumberField F]

private lemma ideal_approximation_constant_pos : 0 < idealApproximationConstant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold idealApproximationConstant
  exact mul_pos (mul_pos two_pos (pow_pos hd 2)) (Real.exp_pos _)

private lemma house_le_of_places_le3 {x : F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w x ≤ R) : house x ≤ R := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hR).2 fun φ => ?_
  rw [canonicalEmbedding.apply_at]
  exact h (InfinitePlace.mk φ)

private lemma finite_integers_of_house_le2 (R : ℝ) : {x : 𝓞 F | house (x : F) ≤ R}.Finite := by
  refine ((Embeddings.finite_of_norm_le F ℂ R).preimage
    (RingOfIntegers.coe_injective.injOn)).subset fun x hx => ?_
  exact ⟨RingOfIntegers.isIntegral_coe x, fun φ => (norm_embedding_le_house _ φ).trans hx⟩

omit [NumberField F] in
private lemma norm_at_place_le_add_sub (w : InfinitePlace F) (x y : mixedSpace F) :
    normAtPlace w y ≤ normAtPlace w x + normAtPlace w (x - y) := by
  rcases isReal_or_isComplex w with hw | hw
  · simp only [normAtPlace_apply_of_isReal hw, Prod.fst_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.1 ⟨w, hw⟩) (x.1 ⟨w, hw⟩ - y.1 ⟨w, hw⟩)
  · simp only [normAtPlace_apply_of_isComplex hw, Prod.snd_sub, Pi.sub_apply]
    simpa using norm_sub_le (x.2 ⟨w, hw⟩) (x.2 ⟨w, hw⟩ - y.2 ⟨w, hw⟩)

omit [NumberField F] in
private lemma norm_at_place_lt_of_mem_convex_body {ρ : ℝ≥0} {x : mixedSpace F}
    (hx : x ∈ convexBodyLT F fun _ => ρ) (w : InfinitePlace F) : normAtPlace w x < ρ := by
  rcases isReal_or_isComplex w with hw | hw
  · rw [normAtPlace_apply_of_isReal hw]
    simpa using Set.mem_univ_pi.1 hx.1 ⟨w, hw⟩
  · rw [normAtPlace_apply_of_isComplex hw]
    simpa using Set.mem_univ_pi.1 hx.2 ⟨w, hw⟩

omit [NumberField F] in
private lemma mem_convex_body_of_places_lt {ρ : ℝ≥0} {x : mixedSpace F}
    (h : ∀ w : InfinitePlace F, normAtPlace w x < ρ) : x ∈ convexBodyLT F fun _ => ρ := by
  refine ⟨Set.mem_univ_pi.2 fun w => ?_, Set.mem_univ_pi.2 fun w => ?_⟩
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isReal w.2]
    exact h w.1
  · rw [mem_ball_zero_iff, ← normAtPlace_apply_of_isComplex w.2]
    exact h w.1

open scoped Classical in
private lemma volume_constant_radius_convex_body (ρ : ℝ≥0) :
    volume (convexBodyLT F fun _ => ρ) = convexBodyLTFactor F * (ρ : ℝ≥0∞) ^ finrank ℚ F := by
  rw [convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow]

private lemma volume_le_house_count_mul_volume {R : ℝ} (hR : 2 * idealApproximationConstant F ≤ R) :
    (R - idealApproximationConstant F) ^ finrank ℚ F ≤
      ({x : 𝓞 F | house (x : F) ≤ R}.ncard : ℝ) * (2 * idealApproximationConstant F) ^ finrank ℚ F := by
  classical
  have hμ : 0 < idealApproximationConstant F := ideal_approximation_constant_pos
  have hfin := finite_integers_of_house_le2 (F := F) R
  set T := hfin.toFinset
  set a : ℝ≥0 := ⟨R - idealApproximationConstant F, by linarith⟩
  set b : ℝ≥0 := ⟨2 * idealApproximationConstant F, by linarith⟩
  have hcover : (convexBodyLT F fun _ => a) ⊆ ⋃ u ∈ T,
      (· + -mixedEmbedding F (u : F)) ⁻¹' convexBodyLT F fun _ => b := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := fractional_ideal_approximation F 1 (fun _ => 1) one_ne_zero (fun _ => one_pos)
      (by simp) x
    obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    simp only [mul_one] at hxu
    refine Set.mem_biUnion (x := v) ?_ ?_
    · rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      change house (v : F) ≤ R
      refine house_le_of_places_le3 (by linarith) fun w => ?_
      have h1 := norm_at_place_le_add_sub w x (mixedEmbedding F (algebraMap (𝓞 F) F v))
      have h2 : normAtPlace w x < R - idealApproximationConstant F := norm_at_place_lt_of_mem_convex_body hx w
      rw [normAtPlace_apply] at h1
      have h3 := hxu w
      rw [RingOfIntegers.coe_eq_algebraMap]
      linarith
    · rw [Set.mem_preimage, ← sub_eq_add_neg]
      refine mem_convex_body_of_places_lt fun w => ?_
      change normAtPlace w _ < 2 * idealApproximationConstant F
      rw [← RingOfIntegers.coe_eq_algebraMap] at hxu
      linarith [hxu w]
  have hvol := (measure_mono (μ := volume) hcover).trans (measure_biUnion_finset_le T _)
  simp only [measure_preimage_add_right, volume_constant_radius_convex_body, Finset.sum_const, nsmul_eq_mul] at hvol
  rw [mul_left_comm] at hvol
  have hnn : convexBodyLTFactor F * a ^ finrank ℚ F ≤
      convexBodyLTFactor F * ((T.card : ℝ≥0) * b ^ finrank ℚ F) := by
    exact_mod_cast hvol
  have hc0 : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 (convexBodyLTFactor_ne_zero (K := F))
  have hle' := le_of_mul_le_mul_left hnn hc0
  have ha : (a : ℝ) = R - idealApproximationConstant F := rfl
  have hb : (b : ℝ) = 2 * idealApproximationConstant F := rfl
  rw [Set.ncard_eq_toFinset_card _ hfin, ← ha, ← hb]
  exact_mod_cast hle'

theorem house_count_lower_bound_by_volume : houseBallCardLowerBound := by
  intro F _ _ R hR
  have hμ : 0 < idealApproximationConstant F := ideal_approximation_constant_pos
  by_cases h2 : 2 * idealApproximationConstant F ≤ R
  · have key := volume_le_house_count_mul_volume h2
    calc (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F
        ≤ ((R - idealApproximationConstant F) / (2 * idealApproximationConstant F)) ^ finrank ℚ F := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = (R - idealApproximationConstant F) ^ finrank ℚ F / (2 * idealApproximationConstant F) ^ finrank ℚ F := div_pow _ _ _
      _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          exact key
  · have h0 : (0 : 𝓞 F) ∈ {x : 𝓞 F | house (x : F) ≤ R} := by
      simpa [house] using hR
    have hn : 0 < {x : 𝓞 F | house (x : F) ≤ R}.ncard :=
      Set.ncard_pos (finite_integers_of_house_le2 R) |>.2 ⟨0, h0⟩
    calc (R / (4 * idealApproximationConstant F)) ^ finrank ℚ F ≤ 1 := by
          refine pow_le_one₀ (by positivity) ?_
          rw [div_le_one (by positivity)]
          linarith
      _ ≤ _ := by exact_mod_cast hn

theorem house_count_lower_bound : houseBallCardLowerBound := house_count_lower_bound_by_volume

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module InfinitePlace

private def placeCoordinate {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : ℝ :=
  if (j : ℕ) = 0 then (w.embedding x).re else (w.embedding x).im

private lemma place_coordinate_sub {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x y : F) : placeCoordinate w j (x - y) = placeCoordinate w j x - placeCoordinate w j y := by
  unfold placeCoordinate
  split_ifs <;> simp [map_sub]

private lemma abs_place_coordinate_le {F : Type} [Field F] (w : InfinitePlace F)
    (j : Fin w.mult) (x : F) : |placeCoordinate w j x| ≤ w x := by
  rw [← norm_embedding_eq]
  unfold placeCoordinate
  split_ifs
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

private lemma place_lt_twice_of_coordinates_lt {F : Type} [Field F]
    (w : InfinitePlace F) (x : F) (r : ℝ) (hr : 0 < r) (h : ∀ j, |placeCoordinate w j x| < r) :
    w x < 2 * r := by
  have hAbsReLt : |(w.embedding x).re| < r := by
    simpa [placeCoordinate] using h ⟨0, mult_pos⟩
  have hAbsImLt : |(w.embedding x).im| < r := by
    by_cases hw : w.IsReal
    · rw [← embedding_of_isReal_apply hw, Complex.ofReal_im, abs_zero]
      exact hr
    · have h1 : 1 < w.mult := by simp [mult, hw]
      simpa [placeCoordinate] using h ⟨1, h1⟩
  rw [← norm_embedding_eq]
  linarith [Complex.norm_le_abs_re_add_abs_im (w.embedding x)]

private lemma ideal_norm_le_prod_places {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)}
    {x : 𝓞 F} (hx : x ∈ I) (h0 : x ≠ 0) :
    (Ideal.absNorm I : ℝ) ≤ ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hx
  have hNonzero : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact h0
  have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hNonzero) (Ideal.absNorm_dvd_absNorm_of_le hle)
  rw [Ideal.absNorm_span_singleton] at hle'
  rw [prod_eq_abs_norm, ← Algebra.coe_norm_int]
  calc (Ideal.absNorm I : ℝ) ≤ ((Algebra.norm ℤ x).natAbs : ℝ) := by exact_mod_cast hle'
    _ = _ := by rw [Nat.cast_natAbs]; push_cast; rfl

private lemma abs_sub_lt_one_of_nat_floor_eq3 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ = ⌊b⌋₊) : |a - b| < 1 := by
  have h1 := Nat.floor_le ha
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb
  have h4 := Nat.lt_floor_add_one b
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

theorem ideal_box_count_by_coordinates : idealBoxCardUpperBound := by
  intro F _ _ I ρ hI hρ
  classical
  set S := {s : 𝓞 F | s ∈ I ∧ ∀ w : InfinitePlace F, w (s : F) ≤ ρ w} with hS
  set P := ∏ w, ρ w ^ w.mult with hPEq
  set N : ℝ := (Ideal.absNorm I : ℝ) with hNSpec
  have hd : 0 < finrank ℚ F := finrank_pos
  by_cases h0 : ∃ w, ρ w = 0
  · obtain ⟨zeroPlace, hw0⟩ := h0
    have hsub : S ⊆ {0} := by
      intro s hs
      have h1 := hs.2 zeroPlace
      rw [hw0] at h1
      by_contra hNonzero
      have hne' : (s : F) ≠ 0 := by exact_mod_cast hNonzero
      exact absurd (pos_iff.2 hne') (not_lt.2 h1)
    have h1 : S.ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton 0)).trans (Set.ncard_singleton 0).le
    calc (S.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have hP0 : 0 ≤ P := Finset.prod_nonneg fun w _ => pow_nonneg (hρ w) _
        exact one_le_pow₀ (le_add_of_nonneg_right (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (div_nonneg hP0 (Nat.cast_nonneg _)) _)))
  push Not at h0
  have hRhoPos : ∀ w, 0 < ρ w := fun w => lt_of_le_of_ne (hρ w) (h0 w).symm
  have hP : 0 < P := Finset.prod_pos fun w _ => pow_pos (hRhoPos w) _
  have hN : 0 < N :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  set μ := (N / P) ^ ((finrank ℚ F : ℝ)⁻¹) with hMuDef
  have hμ : 0 < μ := Real.rpow_pos_of_pos (div_pos hN hP) _
  have hMuPow : μ ^ finrank ℚ F = N / P := Real.rpow_inv_natCast_pow (div_pos hN hP).le hd.ne'
  set t := μ / 2 with htDef2
  have ht : 0 < t := by positivity
  set K := ⌊2 / t⌋₊ with hKDef
  let idx : 𝓞 F → (w : InfinitePlace F) → Fin w.mult → Fin (K + 1) := fun s w j =>
    ⟨min ⌊(placeCoordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ K, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hnn : ∀ s ∈ S, ∀ w j, 0 ≤ (placeCoordinate w j (s : F) + ρ w) / (t * ρ w) := by
    intro s hs w j
    have h1 := (abs_place_coordinate_le w j (s : F)).trans (hs.2 w)
    have h2 := neg_abs_le (placeCoordinate w j (s : F))
    have := mul_pos ht (hRhoPos w)
    apply div_nonneg _ this.le
    linarith
  have hidx : ∀ s ∈ S, ∀ w j, ⌊(placeCoordinate w j (s : F) + ρ w) / (t * ρ w)⌋₊ ≤ K := by
    intro s hs w j
    apply Nat.floor_le_floor
    have h1 := (le_abs_self _).trans ((abs_place_coordinate_le w j (s : F)).trans (hs.2 w))
    have h2 := hRhoPos w
    rw [div_le_div_iff₀ (mul_pos ht h2) ht]
    nlinarith
  have hinj : Set.InjOn idx S := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hNonzero
    have hx : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hNonzero
    have hmem : s₁ - s₂ ∈ I := I.sub_mem hs₁.1 hs₂.1
    have hDiffPlaceLt : ∀ w, w ((s₁ - s₂ : 𝓞 F) : F) < μ * ρ w := by
      intro w
      have hr : 0 < t * ρ w := mul_pos ht (hRhoPos w)
      have := place_lt_twice_of_coordinates_lt w ((s₁ - s₂ : 𝓞 F) : F) (t * ρ w) hr (fun j => by
        have hj := congrArg Fin.val (congrFun (congrFun heq w) j)
        simp only [idx, min_eq_left (hidx s₁ hs₁ w j), min_eq_left (hidx s₂ hs₂ w j)] at hj
        have h1 := abs_sub_lt_one_of_nat_floor_eq3 (hnn s₁ hs₁ w j) (hnn s₂ hs₂ w j) hj
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_of_pos hr,
          div_lt_one hr] at h1
        push_cast
        rwa [place_coordinate_sub])
      have h2 : 2 * (t * ρ w) = μ * ρ w := by rw [htDef2]; ring
      linarith
    have hlt : ∏ w : InfinitePlace F, w ((s₁ - s₂ : 𝓞 F) : F) ^ w.mult <
        ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult :=
      Finset.prod_lt_prod_of_nonempty₀
        (fun w _ => pow_pos (pos_iff.2 (by exact_mod_cast hx)) _)
        (fun w _ => pow_lt_pow_left₀ (hDiffPlaceLt w) (apply_nonneg _ _) mult_ne_zero)
        Finset.univ_nonempty
    have hScaledProdEqN : ∏ w : InfinitePlace F, (μ * ρ w) ^ w.mult = N := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mult_eq, hMuPow, ← hPEq]
      field_simp
    linarith [ideal_norm_le_prod_places hmem hx]
  have hcard : S.ncard ≤ (K + 1) ^ finrank ℚ F := by
    calc S.ncard ≤ (Set.univ : Set ((w : InfinitePlace F) → Fin w.mult → Fin (K + 1))).ncard :=
          Set.ncard_le_ncard_of_injOn idx (fun _ _ => Set.mem_univ _) hinj Set.finite_univ
      _ = (K + 1) ^ finrank ℚ F := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
          simp only [Fintype.card_fun, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
  have hK : (K : ℝ) ≤ 4 * (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    have h1 : (K : ℝ) ≤ 2 / t := Nat.floor_le (by positivity)
    have h2 : (P / N) ^ ((finrank ℚ F : ℝ)⁻¹) = μ⁻¹ := by
      rw [← inv_div, Real.inv_rpow (div_pos hN hP).le]
    rw [h2]
    calc (K : ℝ) ≤ 2 / t := h1
      _ = 4 * μ⁻¹ := by rw [htDef2]; field_simp; ring
  calc (S.ncard : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ finrank ℚ F := by exact_mod_cast hcard
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

theorem ideal_box_count_upper_bound : idealBoxCardUpperBound := ideal_box_count_by_coordinates

end ArithmeticCore.NumberFields

end

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem finite_bounded_house_set (B : ℝ) : {s : 𝓞 F | house (s : F) ≤ B}.Finite := by
  refine ((NumberField.Embeddings.finite_of_norm_le F ℂ B).preimage
    (fun _ _ _ _ h => RingOfIntegers.coe_injective h)).subset fun s hs => ?_
  exact ⟨s.isIntegral_coe, fun φ => (norm_embedding_le_house _ φ).trans hs⟩

private theorem house_sub_le_add (x y : F) : house (x - y) ≤ house x + house y := by
  rw [sub_eq_add_neg]
  refine (house_add_le _ _).trans (le_of_eq ?_)
  simp only [house, map_neg, norm_neg]

private theorem integral_sub4 {x y : F} (hx : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) x)
    (hy : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) y) : hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (x - y) := fun i => by
  obtain ⟨m, hm⟩ := hx i
  obtain ⟨n, hn⟩ := hy i
  exact ⟨m - n, by rw [sub_mul, map_sub, hm, hn]; push_cast; ring⟩

theorem trace_approx_count_le_cover_mul : traceDualApproximationCountBound := by
  intro F _ _ ι b T g R ε hT
  classical
  set L := {s : 𝓞 F | house (s : F) ≤ R ∧ nearTraceDual b ((s : F) * g) ε} with hL
  set M := {s : 𝓞 F | house (s : F) ≤ 2 * R ∧
    ∃ η, hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) η ∧ house ((s : F) * g - η) ≤ 2 * ε} with hM
  have key : ∀ s : 𝓞 F, ∃ p : F × F, s ∈ L → hasIntegralTracePairings b p.1 ∧ house ((s : F) * g - p.1) ≤ ε ∧
      p.2 ∈ T ∧ hasIntegralTracePairings (id : 𝓞 F → 𝓞 F) (p.1 - p.2) := by
    intro s
    by_cases hs : s ∈ L
    · obtain ⟨l, hl, hle⟩ := hs.2
      obtain ⟨t, ht, hlt⟩ := hT l hl
      exact ⟨(l, t), fun _ => ⟨hl, hle, ht, hlt⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  choose P hP using key
  let rep : F → 𝓞 F := fun t => Classical.epsilon fun s => s ∈ L ∧ (P s).2 = t
  have hrep : ∀ s ∈ L, rep (P s).2 ∈ L ∧ (P (rep (P s).2)).2 = (P s).2 := fun s hs =>
    Classical.epsilon_spec (p := fun s' => s' ∈ L ∧ (P s').2 = (P s).2) ⟨s, hs, rfl⟩
  have hmaps : ∀ s ∈ L, ((P s).2, s - rep (P s).2) ∈ (T : Set F) ×ˢ M := by
    intro s hs
    obtain ⟨h0, h0t⟩ := hrep s hs
    obtain ⟨hl, hle, ht, hlt⟩ := hP s hs
    obtain ⟨hLowerBound, hRankBound, hHeightNonneg, hPointCondition⟩ := hP _ h0
    refine ⟨ht, ?_, (P s).1 - (P (rep (P s).2)).1, ?_, ?_⟩
    · have h1 := hs.1
      have h2 := h0.1
      push_cast
      exact (house_sub_le_add _ _).trans (by linarith)
    · convert integral_sub4 hlt hPointCondition using 1
      rw [h0t]
      ring
    · have e : ((s - rep (P s).2 : 𝓞 F) : F) * g - ((P s).1 - (P (rep (P s).2)).1) =
          ((s : F) * g - (P s).1) - ((rep (P s).2 : F) * g - (P (rep (P s).2)).1) := by
        push_cast
        ring
      rw [e]
      exact (house_sub_le_add _ _).trans (by linarith)
  have hinj : Set.InjOn (fun s => ((P s).2, s - rep (P s).2)) L := by
    intro s _ s' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact sub_left_injective h2
  have hfin : ((T : Set F) ×ˢ M).Finite :=
    T.finite_toSet.prod ((finite_bounded_house_set (2 * R)).subset fun s hs => hs.1)
  have hle := Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  rw [Set.ncard_prod, Set.ncard_coe_finset] at hle
  exact_mod_cast hle

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields

open Matrix

theorem extend_integral_pairing_on_kernel : integerKernelFunctionalExtension := by
  classical
  intro d N M y hy
  obtain ⟨r, w, ρ, -, hRhoInj, hRhoBound, -⟩ := exists_kernel_projection_complement M
  let e : Fin N → Fin N → ℤ := fun j => ρ (Pi.single j 1)
  have hint : ∀ j, ∃ m : ℤ, ∑ i, y i * (e j i : ℝ) = m := fun j => hy _ (hRhoInj _)
  choose m hm using hint
  refine ⟨m, fun k hk => ?_⟩
  have hk' : k = ∑ j, k j • e j := by
    have h : ρ k = ∑ j, k j • e j := by
      conv_lhs => rw [← Finset.univ_sum_single k]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show Pi.single j (k j) = k j • (Pi.single j 1 : Fin N → ℤ) by
        ext i; by_cases h : i = j <;> simp [h], map_zsmul]
    exact (hRhoBound k hk).symm.trans h
  have hki : ∀ i, (k i : ℝ) = ∑ j, (k j : ℝ) * (e j i : ℝ) := by
    intro i
    have h := congrFun hk' i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact_mod_cast h
  calc ∑ i, y i * (k i : ℝ) = ∑ i, y i * ∑ j, (k j : ℝ) * (e j i : ℝ) :=
        Finset.sum_congr rfl fun i _ => by rw [← hki i]
    _ = ∑ j, (k j : ℝ) * ∑ i, y i * (e j i : ℝ) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ j, ((m j * k j : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hm j]
        push_cast
        ring

end ArithmeticCore.NumberFields
