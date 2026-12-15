/- Reading edition
Combines fractional ideal estimates and logarithmic norm properties with the product
formula over infinite places to establish the required power scaling.
-/

import P.NumberFields.I.IntegralCoordinatesAndWittGraphData

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields
open scoped nonZeroDivisors

section NumberFields2
variable {F : Type} [Field F] [NumberField F]

private theorem place_le_house (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem log_place_le_log_house {x : 𝓞 F} (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ logHouse x := by
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 (by exact_mod_cast hx)
  exact Real.log_le_log hpos ((place_le_house w _).trans (le_max_right _ _))

private theorem log_house_le_of_log_places_le {x : 𝓞 F} (hx : x ≠ 0) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, Real.log (w (x : F)) ≤ L) : logHouse x ≤ L := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have hpos : 0 < InfinitePlace.mk φ (x : F) := InfinitePlace.pos_iff.2 hx'
    have h2 := (Real.log_le_iff_le_exp hpos).1 (h (InfinitePlace.mk φ))
    simpa using h2
  unfold logHouse
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) (max_le (Real.one_le_exp hL) h1)
    _ = L := Real.log_exp L

private theorem abs_norm_eq_prod_places (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  rw [h1]
  push_cast
  rfl

private theorem sum_mult_log_place_eq_log_norm2 {x : 𝓞 F} (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [abs_norm_eq_prod_places, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end NumberFields2

theorem power_scaling_of_place_bounds (hB : fractionalIdealPlaceBounds) (hC : NumberFieldConstantBounds) (hL : LogNormProperties) : PowerScalingExists := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, hConstantBound, -, -, -⟩ := hC F
  obtain ⟨hNonneg, hUpper, -, -, hLogEstimate⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < idealApproximationConstant F := by linarith
  have hℓ : logApproximationFactor F = Real.log 3 + Real.log (idealApproximationConstant F) := by
    unfold logApproximationFactor
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogNonneg : 0 ≤ Real.log (idealApproximationConstant F) := Real.log_nonneg (by linarith)
  have hLogThreePos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hEllNonneg : 0 ≤ logApproximationFactor F := by linarith
  set A := logNorm2 y with hA
  set g : InfinitePlace F → ℝ := fun w => (Real.log (w (y : F)) - A) / r with hg
  have hMulGEq : ∀ w, (r : ℝ) * g w = Real.log (w (y : F)) - A := fun w => by
    simp only [hg]
    field_simp
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e : ∀ w : InfinitePlace F,
        (w.mult : ℝ) * g w = ((w.mult : ℝ) * Real.log (w (y : F)) - (w.mult : ℝ) * A) / r := by
      intro w
      simp only [hg]
      ring
    have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_mult_log_place_eq_log_norm2 hy, hLogEstimate, hm, sub_self, zero_div]
  have hExpProdOne : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult = 1 := by
    rw [← Real.exp_zero, ← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Real.exp_nat_mul]
  obtain ⟨b, hb1, hb⟩ := hB F 1 (fun w => Real.exp (g w)) one_ne_zero (fun w => Real.exp_pos _)
    (by rw [hExpProdOne, FractionalIdeal.absNorm_one]; simp)
  obtain ⟨β, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hb1
  change ∀ w : InfinitePlace F, idealApproximationConstant F * Real.exp (g w) ≤ w (β : F) ∧
    w (β : F) ≤ 3 * idealApproximationConstant F * Real.exp (g w) at hb
  have place : InfinitePlace F := Classical.arbitrary _
  have hBetaPlacePos : ∀ w : InfinitePlace F, 0 < w (β : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hb w).1
  have hβ' : (β : F) ≠ 0 := fun h => by simpa [h] using hBetaPlacePos place
  have hLogBetaBounds : ∀ w : InfinitePlace F, Real.log (idealApproximationConstant F) + g w ≤ Real.log (w (β : F)) ∧
      Real.log (w (β : F)) ≤ logApproximationFactor F + g w := by
    intro w
    constructor
    · rw [← Real.log_exp (g w), ← Real.log_mul hμ0.ne' (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (hb w).1
    · rw [← Real.log_exp (g w), logApproximationFactor, ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_le_log (hBetaPlacePos w) (hb w).2
  have hnorm : ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, (3 * idealApproximationConstant F) ^ w.mult := by
    rw [FractionalIdeal.absNorm_span_singleton]
    have e : ((|Algebra.norm ℚ (β : F)| : ℚ) : ℝ) = ∏ w : InfinitePlace F, w (β : F) ^ w.mult := by
      rw [InfinitePlace.prod_eq_abs_norm]
    rw [e]
    calc ∏ w : InfinitePlace F, w (β : F) ^ w.mult
        ≤ ∏ w : InfinitePlace F, (3 * idealApproximationConstant F * Real.exp (g w)) ^ w.mult :=
by
          gcongr with w
          exact (hb w).2
      _ = ∏ w : InfinitePlace F, (3 * idealApproximationConstant F) ^ w.mult := by
          rw [← mul_one (∏ w : InfinitePlace F, (3 * idealApproximationConstant F) ^ w.mult), ← hExpProdOne,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [mul_pow]
  have hI : FractionalIdeal.spanSingleton (𝓞 F)⁰ (β : F) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hβ'
  obtain ⟨s, hs1, hs⟩ := hB F _ (fun _ => 3 * idealApproximationConstant F) hI (fun _ => by positivity) hnorm
  obtain ⟨ζ, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hs1
  have hZetaSmulBeta : ζ • (β : F) = ((ζ * β : 𝓞 F) : F) := by
    rw [Algebra.smul_def]
    push_cast
    rfl
  rw [hZetaSmulBeta] at hs
  have hws : ∀ w : InfinitePlace F, 0 < w ((ζ * β : 𝓞 F) : F) := fun w =>
    lt_of_lt_of_le (by positivity) (hs w).1
  have hs0 : ζ * β ≠ 0 := fun h => by simpa [h] using hws place
  have hZetaNeZero : ζ ≠ 0 := left_ne_zero_of_mul hs0
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hZetaNeZero
  have hLogZetaBetaLe : ∀ w : InfinitePlace F, Real.log (w ((ζ * β : 𝓞 F) : F)) ≤ 2 * logApproximationFactor F := by
    intro w
    have h := Real.log_le_log (hws w) (hs w).2
    rw [Real.log_mul (by positivity) (by positivity)] at h
    have hc : logApproximationFactor F = Real.log (3 * idealApproximationConstant F) := rfl
    linarith
  refine ⟨β, ζ, ζ * β, rfl, hs0, log_house_le_of_log_places_le hs0 (by linarith) hLogZetaBetaLe, ?_, ?_⟩
  ·
    have hBetaNeZero : β ≠ 0 := by exact_mod_cast hβ'
    have hEllAddDivNonneg : 0 ≤ logApproximationFactor F + (logHouse y - A) / r := add_nonneg hEllNonneg (div_nonneg (by linarith) hr'.le)
    have h := log_house_le_of_log_places_le hBetaNeZero hEllAddDivNonneg fun w => by
      have h1 : g w ≤ (logHouse y - A) / r := by
        simp only [hg]
        exact div_le_div_of_nonneg_right (by linarith [log_place_le_log_house hy w]) hr'.le
      linarith [(hLogBetaBounds w).2]
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h2
    linarith
  ·
    have hYZetaPowNeZero : y * ζ ^ r ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hZetaNeZero)
    refine log_house_le_of_log_places_le hYZetaPowNeZero (by positivity) fun w => ?_
    have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hZetaPlacePos : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) = Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hZetaPlacePos r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hZetaPlacePos.ne' (hBetaPlacePos w).ne']
    have hLogZetaLe : Real.log (w (ζ : F)) ≤ 2 * logApproximationFactor F - Real.log (idealApproximationConstant F) - g w := by
      linarith [hLogZetaBetaLe w, (hLogBetaBounds w).1]
    have h3 := mul_le_mul_of_nonneg_left hLogZetaLe hr'.le
    rw [mul_sub, mul_sub, hMulGEq w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogNonneg]

end ArithmeticCore.NumberFields.CoordDual.Data2
