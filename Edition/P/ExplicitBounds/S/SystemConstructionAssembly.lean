/- Reading edition
Combines prime counting, approximate point existence, Gram bounds, combination laws and
cutoff comparisons to construct a good system with prescribed sizes matching a given scale
setup.
-/

import P.ExplicitBounds.P.PrimeFrameEstimateParameters
import P.ExplicitBounds.P.PrimeWindowCounting
import P.ExplicitBounds.A.ApproxPointFromCertificate
import P.ExplicitBounds.C.CoordinateUpdateGramBounds
import P.ExplicitBounds.C.CutoffMomentComparison
import P.ExplicitBounds.S.ScaleCombinationProperties

noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
    AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone

def ExistsSystemForSizes : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : ScaleFrameData d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.logScale ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.logScale ^ 3 →
  ∃ S : PrimeFrameData d n, PrimeFrameScaleBounds S W.exponent3 W.scale W.logScale ∧ S.sizes = 𝔖 ∧
    S.degreeEstimateConstant = W.degreeEstimateConstant ∧ S.spanningFamily = W.spanningFamily ∧ S.frame2 = W.frame2

def SystemOfIngredients : Prop := PrimeWindowAvoidsSmallSet → ApproxPointExists → GramBoundScale →
  ScaleCombinationLaws → CutoffSumComparison → ExistsSystemForSizes

private theorem budget_ineq_main {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hYNonneg : 0 ≤ Y)
    (hY : Y ≤ J) (hIndexJ : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have hXNonneg : 0 ≤ X := le_trans (by positivity) hX
  have hJNonneg : 0 ≤ J := le_trans (by positivity) hIndexJ
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hYNonneg (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hXNonneg hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 hJNonneg

private theorem budget_ineq_error {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have htPos : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have hSixLe : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem system_of_ingredients : SystemOfIngredients := by
  intro hAdmissible hWitness hDensity hEstimates scale_bound A d n W 𝔖 h𝔖 hcard
  have hL : LargeScaleConditions n W.exponent3 W.logExponent W.degreeEstimateConstant W.scale W.logScale :=
    W.hLogLarge
  have ht : (20 : ℝ) ≤ W.logScale := by linarith [hL.htLarge.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hOneLeT : 1 ≤ W.logScale := by linarith
  have htJ : ∀ i ≤ 500, W.logScale ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ hOneLeT (by have := hL.hbLarge; omega)).trans hL.hPowB
  have hIndexJ : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have hJNonneg : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => hWitness W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set coverSet := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have hBadCard2 : (coverSet.card : ℝ) ≤ (primeDivisors W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.logScale⁻¹ ^ 3 * primeDivisors W.scale + 2 * W.scale ^ 4
    have h1 : (coverSet.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (coverSet.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.logScale⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hNCardLe : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ primeDivisors W.scale := Nat.cast_nonneg _
    calc (coverSet.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.logScale⁻¹ ^ 3) * primeDivisors W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * primeDivisors W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (primeDivisors W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos hJNonneg 5]
  obtain ⟨hWitnessSet, hWitnessSpec⟩ := hAdmissible W.scale hIndexJ coverSet hBadCard2
  have mem : ∀ P ∈ scalePrimes W.scale \ coverSet, P ∈ scalePrimes W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := scale_bound W
  have hPowLeCeil : W.logScale ^ W.exponent3 ≤ (ceilLogPow W.exponent3 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    degreeEstimateConstant := W.degreeEstimateConstant
    hScaleBound29 := W.hScaleBound29
    primeDivisors := scalePrimes W.scale \ coverSet
    bound2 := ⌈W.scale ^ 10⌉₊
    width2 := 11 * W.logScale
    hSecond := fun P hP => ⟨(hWitnessSpec P (mem P hP)).2.2.1, (hWitnessSpec P (mem P hP)).2.2.2⟩
    lam := ceilLogPow W.exponent3 W.scale
    κ := ackermannBound2 W.scale W.sizeSet
    κ₁ := linearBudget W.scale W.sizeSet
    κ' := CoordinateModels.intervalFirstMomentSum (etaOfScale W.scale) W.sizeSet
    hKNonneg7 := le_trans (by positivity) hK.1
    frameApproximationError := W.frameApproximationError
    spanningFamily := W.spanningFamily
    frame2 := W.frame2
    hDependent := fun P hP => (hEstimates W P (mem P hP)).1
    hFourth3 := fun P hP => (hEstimates W P (mem P hP)).2.2.2
    isExact := fun P hP => (hEstimates W P (mem P hP)).2.1
    hThird2 := fun P hP => (hEstimates W P (mem P hP)).2.2.1
    frameErrorBound := W.frameErrorBound
    auxiliary_arithmetic_input := fun P hP => (hDensity W).1 P (mem P hP)
    sizes := 𝔖
    hSqLe15 := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    logPowerCutoff := W.logPowerCutoff
    inverseSqrtLogError := W.inverseSqrtLogError
    degreeBudget := W.degreeBudget
    logPowerBudget := W.logPowerBudget
    scale3 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun hMem => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hMem⟩⟩
    quarterRootScale := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    cutoffAt := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    hOneLeFloor := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    hWeightPos6 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { cardLower := hWitnessSet
      hFirst6 := fun P hP => ⟨(hWitnessSpec P (mem P hP)).1, (hWitnessSpec P (mem P hP)).2.1⟩
      bound2 := Nat.le_ceil _
      width2 := rfl
      degreeEstimateConstant := hL.htLarge.2.2
      lam := NNReal.coe_natCast _
      hKBound6 := by dsimp only; exact_mod_cast hK
      frameApproximationError := ?_
      frameErrorBound := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (hDensity W).2 k s hk hs0 hs
      logPowerCutoff := Nat.floor_le (by positivity)
      inverseSqrtLogError := rfl
      degreeBudget := ?_
      logPowerBudget := ?_
      scale3 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      quarterRootScale := rfl
      cutoffAt := rfl
      η := rfl }
  · simp only [ScaleFrameData.frameApproximationError, etaOfScale, NNReal.coe_natCast, ScaleFrameData.logScale]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [ScaleFrameData.degreeBudget, NNReal.coe_natCast]
    have h0 := W.hScaleBound29.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.logScale ^ 19 ≤ W.logScale ^ W.exponent3 := by
      calc 4 * W.logScale ^ 19 ≤ W.logScale * W.logScale ^ 19 := by gcongr; linarith
        _ = W.logScale ^ 20 := by ring
        _ ≤ W.logScale ^ W.exponent3 := pow_le_pow_right₀ hOneLeT hL.hbLarge
    have hEightLe : 8 * W.logScale ^ 31 ≤ W.scale := by
      calc 8 * W.logScale ^ 31 ≤ W.logScale * W.logScale ^ 31 := by gcongr; linarith
        _ = W.logScale ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert budget_ineq_main hOneLeT hX (by positivity) hL.hPowC hEightLe hL.htLarge.2.2 hPowLeCeil
      using 2
    ring
  · simp only [ScaleFrameData.logPowerBudget, NNReal.coe_natCast]
    have hb := hL.hbLarge
    refine budget_ineq_error ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem exists_system_for_sizes : ExistsSystemForSizes :=
  system_of_ingredients (prime_window_avoid_of_card prime_window_card_lower)
    (approx_point_of_certificate approx_certificate_exists) (gram_bound_scale_of_generic gram_bound_generic)
    scale_combination_laws cutoff_sum_comparison

end ArithBounds
