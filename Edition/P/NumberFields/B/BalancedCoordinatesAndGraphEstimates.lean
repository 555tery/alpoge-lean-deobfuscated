/- Reading edition
Uses fractional ideal approximation to balance integral coordinates and control power
scaling, then combines arithmetic estimates to obtain the required graph bounds.
-/

import P.NumberFields.A.ArithmeticEstimatesForIntegralGraphData
import P.NumberFields.P.PowerDecompositionViaIdealApproximation
import P.NumberFields.I.IntegralGraphDataConstructionPart2
import P.Arithmetic.B.BinaryShearsAndBoundedBezoutIdentities
import P.Arithmetic.A.ArchimedeanShearSelectionAndBounds
import P.Arithmetic.B.BinaryFormEvaluationAndPrimeLoss
import P.Arithmetic.H.HeightNormFormulaDuplicate
import P.Arithmetic.I.IdealPowerfulPartDecomposition

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.NumberFields
open scoped nonZeroDivisors

namespace BalancedIntegralPairExists

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem span_pair_ne_bot_of_right_ne_zero {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem absNorm_span_pair_pos {a b : 𝓞 F} (hb : b ≠ 0) :
    (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := span_pair_ne_bot_of_right_ne_zero (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem coe_span_pair_ne_zero {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (span_pair_ne_bot_of_right_ne_zero hb)

theorem abs_norm_inv_span_pair (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem prod_exp_height_eq_inv_absNorm (hP : ArithmeticCore.SquarefreeHomogeneousForm.ProjectiveHeightFormula) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (StatementData.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (StatementData.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (StatementData.ht ((a : F) / b) - Real.log
        (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (StatementData.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (StatementData.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
              (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (absNorm_span_pair_pos hb)]

theorem integral_pair_of_mem_inv_span {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (coe_span_pair_ne_zero hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end BalancedIntegralPairExists

open BalancedIntegralPairExists in
theorem balanced_pair_of_place_bounds (hB : fractionalIdealPlaceBounds) (hP : ArithmeticCore.SquarefreeHomogeneousForm.ProjectiveHeightFormula) (hC : NumberFieldConstantBounds) :
    BalancedIntegralPairExists := by
  intro F _ _ a b hb
  have hμ : 0 < idealApproximationConstant F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w =>
      Real.exp (StatementData.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (coe_span_pair_ne_zero hb)) (fun w => Real.exp_pos _)
    (by rw [abs_norm_inv_span_pair, prod_exp_height_eq_inv_absNorm hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := integral_pair_of_mem_inv_span hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hb1NeZero : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) =
      w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have hHeightProd : ∀ w : InfinitePlace F, Real.exp
      (StatementData.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (StatementData.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← hHeightProd w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le,
        mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hDivEq : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hb1NeZero, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hb1NeZero
    rw [hDivEq] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        logApproximationFactor F + StatementData.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b)) :=
          mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * idealApproximationConstant F * Real.exp (StatementData.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = logApproximationFactor F + StatementData.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, logApproximationFactor]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (logApproximationFactor F + StatementData.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end ArithmeticCore.NumberFields.CoordDual.Data2

end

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
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) =
        Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  rw [abs_norm_eq_prod_places, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

end NumberFields2

theorem power_scaling_of_place_bounds (hB : fractionalIdealPlaceBounds) (hC : NumberFieldConstantBounds) (hL : LogNormProperties) :
    PowerScalingExists := by
  classical
  intro F _ _ r hr y hy
  obtain ⟨-, hConstantBound, -, -, -⟩ := hC F
  obtain ⟨hNonneg, hUpper, -, -, hLogEstimate⟩ := hL F y y hy hy
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hμ0 : 0 < idealApproximationConstant F := by linarith
  have hℓ : logApproximationFactor F = Real.log 3 + Real.log (idealApproximationConstant F) := by
    unfold logApproximationFactor
    rw [Real.log_mul (by norm_num) hμ0.ne']
  have hLogNonneg2 : 0 ≤ Real.log (idealApproximationConstant F) := Real.log_nonneg (by linarith)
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
    rw [Finset.sum_congr rfl fun w _ => e w, ← Finset.sum_div, Finset.sum_sub_distrib,
        ← Finset.sum_mul,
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
    have hLBound : 0 ≤ logApproximationFactor F + (logHouse y - A) / r := add_nonneg hEllNonneg (div_nonneg (by linarith) hr'.le)
    have h := log_house_le_of_log_places_le hBetaNeZero hLBound fun w => by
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
    have hZetaVal : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : Real.log (w ((y * ζ ^ r : 𝓞 F) : F)) =
        Real.log (w (y : F)) + r * Real.log (w (ζ : F)) := by
      push_cast
      rw [map_mul, map_pow, Real.log_mul hwy.ne' (pow_pos hZetaVal r).ne', Real.log_pow]
    have e2 : Real.log (w ((ζ * β : 𝓞 F) : F)) = Real.log (w (ζ : F)) + Real.log (w (β : F)) := by
      push_cast
      rw [map_mul, Real.log_mul hZetaVal.ne' (hBetaPlacePos w).ne']
    have hLogZetaLe : Real.log (w (ζ : F)) ≤ 2 * logApproximationFactor F - Real.log (idealApproximationConstant F) - g w := by
      linarith [hLogZetaBetaLe w, (hLogBetaBounds w).1]
    have h3 := mul_le_mul_of_nonneg_left hLogZetaLe hr'.le
    rw [mul_sub, mul_sub, hMulGEq w] at h3
    rw [e1]
    nlinarith [mul_nonneg hr'.le hLogNonneg2]

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open NumberField Module ArithmeticCore.HeightElimination ArithmeticCore.NumberFields

private lemma quadratic_poly_le_pow_five {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have hqSq : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have hrFourth : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma graph_error_le_scaled_fifth_power {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hLogLe : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤
      ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (quadratic_poly_le_pow_five (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have h6 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem graph_bounds_of_integral_data (hC : NumberFieldConstantBounds) (hL : LogNormProperties) : GraphBoundsOfIntegralData := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH hHBound R
  obtain ⟨hD, hμ, hCParam, hΛ, hCLast⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ logApproximationFactor F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hLBound : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have hLogMono : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hLogRankBound : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤
      fieldComplexity F * (2 + Real.log ((q : ℝ) + 1)) := by
    have hLogNonneg : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have hLogFinrank : 1 + Real.log (finrank ℚ F) ≤ fieldComplexity F := by
      unfold fieldComplexity
      linarith
    exact (hCLast q).trans (mul_le_mul_of_nonneg_right hLogFinrank (by linarith))
  have hE := graph_error_le_scaled_fifth_power hr hH hΛ hCParam hLogRankBound
  have ho : heightThreshold7 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + fieldComplexity F) := rfl
  rw [← ho] at hE
  have hqLNonneg : 0 ≤ (q : ℝ) * logApproximationFactor F := mul_nonneg hq hℓ
  have hrLNonneg : 0 ≤ (r : ℝ) * logApproximationFactor F := mul_nonneg (by linarith) hℓ
  have hr4LNonneg : 0 ≤ (r : ℝ) ^ 4 * logApproximationFactor F := mul_nonneg (by positivity) hℓ
  have hqLogNonneg : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq hLBound
  have hThresholdNonneg : 0 ≤ heightThreshold7 q r F H := by linarith
  have hHNonneg : 0 ≤ h := hThresholdNonneg.trans hHBound
  have hqHNonneg : 0 ≤ (q : ℝ) * h := mul_nonneg hq hHNonneg
  have hqThreshNonneg : 0 ≤ (q : ℝ) * heightThreshold7 q r F H := mul_nonneg hq hThresholdNonneg
  have hKHNonneg : 0 ≤ (K : ℝ) * h := mul_nonneg hK hHNonneg
  have hKThreshNonneg : 0 ≤ (K : ℝ) * heightThreshold7 q r F H := mul_nonneg hK hThresholdNonneg
  obtain ⟨hNonneg, hSecondBound2, -⟩ := hL F (shearedFormValue j G z) (shearedFormValue j G z) R.value_ne_zero_iff_isUnitAt2 R.value_ne_zero_iff_isUnitAt2
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, h6, hSize3, hSize4, hu⟩ := R.sizes
  have hφ := R.logHouseBound2
  have hLog2Le : logHouse (z (.inl 2)) ≤ r * logHouse (z (.inl 2)) :=
    le_mul_of_one_le_left (logHouse_nonneg2 _) (by linarith)
  have hLog0Le : logHouse (z (.inl 0)) ≤ h + heightThreshold7 q r F H := by linarith
  have hKBound11 : (K : ℝ) * logHouse (z (.inl 0)) ≤ K * (h + heightThreshold7 q r F H) :=
      mul_le_mul_of_nonneg_left hLog0Le hK
  have hLowerZ0 : h - heightThreshold7 q r F H ≤ logNorm2 (z (.inl 0)) := by linarith
  have hKReal : (K : ℝ) * (h - heightThreshold7 q r F H) ≤ K * logNorm2 (z (.inl 0)) :=
      mul_le_mul_of_nonneg_left hLowerZ0 hK
  have hrLogS0 : (r : ℝ) * logHouse s₀ ≤ r * (2 * logApproximationFactor F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have hLog0Bound : logHouse (z (.inl 0)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog1Bound : logHouse (z (.inl 1)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog2Bound : logHouse (z (.inl 2)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog3Bound : logHouse (z (.inl 3)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog7Bound : logHouse (z (.inl 7)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog4Bound : logHouse (z (.inl 4)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog5Bound : logHouse (z (.inl 5)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog6Bound : logHouse (z (.inl 6)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog8Bound : logHouse (z (.inl 8)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  have hLog9Bound : logHouse (z (.inl 9)) ≤ (K + q + 1) * (h + heightThreshold7 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith,
      fun i => by linarith [R.coeff i]⟩,
    ⟨hNonneg, by linarith⟩, ⟨hLog0Le, by linarith, hLowerZ0⟩, ⟨by linarith, by linarith⟩, by
      linarith [R.auxiliary_structure_of_components], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [hLog0Bound, hLog1Bound, hLog2Bound, hLog3Bound, hLog4Bound, hLog5Bound, hLog6Bound, hLog7Bound, hLog8Bound, hLog9Bound]
  · linarith [hu i]

end ArithmeticCore.NumberFields.CoordDual.Data2

end

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual.Data2
open ArithmeticCore.NumberFields

theorem graph_data_of_place_and_remainder (hBE : fractionalIdealPlaceBounds) (hSR : boundedIntegralRemainder) : WitnessSystemExistence :=
  graph_data_of_integral_components (shear_threshold_of_constant_bounds number_field_constant_bounds)
    (integral_graph_data_of_components number_field_constant_bounds log_norm_properties
      (bounded_sheared_pair_of_components (balanced_pair_of_place_bounds hBE (ArithmeticCore.SquarefreeHomogeneousForm.projective_height_of_quotient_formula ArithmeticCore.F.height_norm_formula) number_field_constant_bounds)
          number_field_constant_bounds
        ArithmeticCore.SquarefreeHomogeneousForm.exists_bounded_good_shear ArithmeticCore.SquarefreeHomogeneousForm.shear_identities ArithmeticCore.SquarefreeHomogeneousForm.shear_coeff_log_house_bound
        ArithmeticCore.SquarefreeHomogeneousForm.homogeneous_eval_log_house_bound ArithmeticCore.SquarefreeHomogeneousForm.eval_radical_le_loss_add_log_norm
            ArithmeticCore.SquarefreeHomogeneousForm.loss_eq_of_cross_mul_eq
        (ArithmeticCore.SquarefreeHomogeneousForm.loss_shear_of_shear_identities ArithmeticCore.SquarefreeHomogeneousForm.shear_identities))
      (power_scaling_of_place_bounds hBE number_field_constant_bounds log_norm_properties)
          (bounded_power_decomposition_of_bounds hBE ArithmeticCore.F.ideal_power_factorization_bound number_field_constant_bounds log_norm_properties)
      (product_relation_of_remainder hSR number_field_constant_bounds) (bounded_linear_combination_of_bounds hBE hSR number_field_constant_bounds))
    (graph_bounds_of_integral_data number_field_constant_bounds log_norm_properties)

end ArithmeticCore.NumberFields.CoordDual.Data2

end
