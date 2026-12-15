/- Reading edition
Represents a field element bounded by two at every infinite place as a fraction of
algebraic integers with controlled denominator sizes and generated ideal norm.
-/

import P.NumberFields.C.CurveInputHeightNonnegativity
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.Arithmetic.H.HeightFromNormAndFinitePlaces

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem two_le_ideal_approximation_constant : 2 ≤ idealApproximationConstant F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (log_root_discriminant_nonneg F)
  have hDistLe5 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  unfold idealApproximationConstant
  nlinarith

theorem six_le_exp_two : (6 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.exp_one_gt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  nlinarith

theorem three_mul_approx_const_le_exp : 3 * idealApproximationConstant F ≤ Real.exp (2 * fieldConstant2 F) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_nonneg hd
  have hr := log_root_discriminant_nonneg F
  have hx : Real.exp (logRootDiscriminant F) ≤ Real.exp (2 * logRootDiscriminant F) := Real.exp_le_exp.2 (by linarith)
  have hDistLe5 : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * Real.log (finrank ℚ F)) := by
    rw [show (2 : ℝ) * Real.log (finrank ℚ F) = ((2 : ℕ) : ℝ) * Real.log (finrank ℚ F) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc 3 * idealApproximationConstant F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F) := by
        unfold idealApproximationConstant; ring
    _ ≤ Real.exp 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (2 * logRootDiscriminant F) := by
        gcongr
        exact six_le_exp_two
    _ = Real.exp (2 + 2 * Real.log (finrank ℚ F) + 2 * logRootDiscriminant F) := by
        rw [Real.exp_add, Real.exp_add, hDistLe5]
    _ ≤ Real.exp (2 * fieldConstant2 F) := Real.exp_le_exp.2 (by unfold fieldConstant2; nlinarith)

theorem exists_bounded_integral_fraction (t : F) (ht : ∀ w : InfinitePlace F, w t ≤ 2) :
    ∃ x z : 𝓞 F, x ≠ 0 ∧ (z : F) = t * x ∧
      (∀ w : InfinitePlace F, idealApproximationConstant F * Real.exp (StatementData.ht t) ≤ 2 * w (x : F) ∧
        w (x : F) ≤ 3 * idealApproximationConstant F * Real.exp (StatementData.ht t)) ∧
      StatementData.ht t - Real.log 2 ≤ logNorm2 x ∧
      (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * idealApproximationConstant F) ^ finrank ℚ F := by
  classical
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < idealApproximationConstant F := lt_of_lt_of_le two_pos two_le_ideal_approximation_constant
  obtain ⟨a', c', hDenomMem, hDivEq2⟩ := IsFractionRing.div_surjective (A := 𝓞 F) t
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero hDenomMem
  have hUnitRelation : (a' : F) / (c' : F) = t := hDivEq2
  have hcPrimeNeZero : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have hPowAux4 : (a' : F) = t * c' := by rw [← hUnitRelation]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, hSpanEq⟩ := (Ideal.dvd_iff_le).2 hle
  have hSpanNeBot : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hJNe : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at hSpanEq; exact hSpanNeBot hSpanEq
  have hPairNeBot : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hSpanEq; exact hSpanNeBot hSpanEq
  have hMulIntegral : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = t * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [hSpanEq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ hcPrimeNeZero
    rw [hz', hPowAux4]; ring
  have hNormJPos : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJNe (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hNormPairPos : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => hPairNeBot (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hnorm : ArithmeticCore.F.logNorm2 c' =
      Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + Real.log (Ideal.absNorm J : ℝ) := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [hSpanEq, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold ArithmeticCore.F.logNorm2
    rw [← Real.log_mul hNormPairPos.ne' hNormJPos.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  set h := StatementData.ht t with hDef2
  set S := ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hS2 : S ≤ finrank ℚ F * Real.log 2 := by
    calc S ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le one_le_two (ht w))
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hOneLeF := ArithmeticCore.F.height_norm_formula F a' c' hc0
  rw [hUnitRelation, hnorm] at hOneLeF
  have hHeight : (finrank ℚ F : ℝ) * h = Real.log (Ideal.absNorm J : ℝ) + S := by linarith
  set goodSet4 : InfinitePlace F → ℝ := fun w => Real.exp (h - Real.log (max 1 (w t))) with hwAux
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * (h - Real.log (max 1 (w t))) = finrank ℚ F * h - S := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hProdBound : ∏ w, goodSet4 w ^ w.mult = Real.exp (finrank ℚ F * h - S) := by
    rw [← hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [Real.exp_nat_mul]
  have hPlaceUpper : ∀ w, goodSet4 w ≤ Real.exp h := fun w =>
    Real.exp_le_exp.2 (by have := Real.log_nonneg (le_max_left 1 (w t)); linarith)
  have hPlaceLower2 : ∀ w, Real.exp h ≤ 2 * goodSet4 w := by
    intro w
    have hm : 0 < max 1 (w t) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have e : goodSet4 w = Real.exp h / max 1 (w t) := by
      simp only [hwAux]; rw [Real.exp_sub, Real.exp_log hm]
    rw [e, mul_div_assoc', le_div_iff₀ hm]
    have := max_le one_le_two (ht w)
    have := Real.exp_pos h
    nlinarith
  have hGen4 : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJNe
  obtain ⟨u, hu, hMeasurable⟩ := small_ideal_element_of_approximation F (J : FractionalIdeal (𝓞 F)⁰ F) goodSet4 hGen4 (fun w => Real.exp_pos _) (by
    rw [FractionalIdeal.coeIdeal_absNorm, hProdBound, show (finrank ℚ F : ℝ) * h - S = Real.log (Ideal.absNorm J : ℝ) by
      linarith, Real.exp_log hNormJPos]
    push_cast; exact le_rfl)
  obtain ⟨x, hxJ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  obtain ⟨z, hz⟩ := hMulIntegral x hxJ
  have hxw : ∀ w : InfinitePlace F, idealApproximationConstant F * Real.exp h ≤ 2 * w (x : F) ∧
      w (x : F) ≤ 3 * idealApproximationConstant F * Real.exp h := by
    intro w
    obtain ⟨h1, h2⟩ := hMeasurable w
    have a1 := mul_le_mul_of_nonneg_left (hPlaceLower2 w) hμ.le
    have a2 := mul_le_mul_of_nonneg_left (hPlaceUpper w) (by positivity : (0 : ℝ) ≤ 3 * idealApproximationConstant F)
    exact ⟨by nlinarith, by nlinarith⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have := (hxw (Classical.arbitrary _)).1
    rw [h0] at this
    simp at this
    have := Real.exp_pos h
    nlinarith
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx0
  have hzx : (z : F) / (x : F) = t := by rw [hz, mul_div_assoc, div_self hxF, mul_one]
  have hNormSq := ArithmeticCore.F.height_norm_formula F z x hx0
  rw [hzx] at hNormSq
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx0 (h0 x (by simp))
  have hIdealNormPos3 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have hIdealNormLower : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm (Ideal.span {z, x}) ≠ 0 := fun h => hI0 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hAbsNormPos5 : 0 < |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx0)
  have hAbsNormProd : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast; rfl
  refine ⟨x, z, hx0, hz, hxw, ?_, ?_⟩
  ·
    have hLow4 : (finrank ℚ F : ℝ) * (h - Real.log 2) ≤ ArithmeticCore.F.logNorm2 x := by nlinarith
    unfold logNorm2 ArithmeticCore.integerLogHeight
    rw [le_div_iff₀ hFinrankPos]
    refine le_trans ?_ (Real.log_le_log hAbsNormPos5 (le_max_right _ _))
    unfold ArithmeticCore.F.logNorm2 at hLow4
    linarith
  ·
    have hInd2 : ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ (3 * idealApproximationConstant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
      calc ∏ w : InfinitePlace F, w (x : F) ^ w.mult ≤ ∏ w : InfinitePlace F, (3 * idealApproximationConstant F * goodSet4 w) ^ w.mult :=
            Finset.prod_le_prod₀ (fun w _ => pow_nonneg (AbsoluteValue.nonneg _ _) _)
              (fun w _ => pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hMeasurable w).2 _)
        _ = (3 * idealApproximationConstant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) := by
            rw [Finset.prod_congr rfl (fun w _ => mul_pow (3 * idealApproximationConstant F) (goodSet4 w) w.mult), Finset.prod_mul_distrib,
              Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, hProdBound]
    have hLogEq4 : Real.log (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = ArithmeticCore.F.logNorm2 x + S - finrank ℚ F * h := by
      linarith
    have e : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| * Real.exp (S - finrank ℚ F * h) := by
      rw [← Real.exp_log hIdealNormPos3, hLogEq4, ← Real.exp_log hAbsNormPos5]
      unfold ArithmeticCore.F.logNorm2
      rw [← Real.exp_add]; ring_nf
    rw [e, hAbsNormProd]
    calc (∏ w : InfinitePlace F, w (x : F) ^ w.mult) * Real.exp (S - finrank ℚ F * h)
        ≤ (3 * idealApproximationConstant F) ^ finrank ℚ F * Real.exp (finrank ℚ F * h - S) * Real.exp (S - finrank ℚ F * h) :=
          mul_le_mul_of_nonneg_right hInd2 (Real.exp_pos _).le
      _ = (3 * idealApproximationConstant F) ^ finrank ℚ F := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf; simp

end ArithmeticCore.NumberFields
