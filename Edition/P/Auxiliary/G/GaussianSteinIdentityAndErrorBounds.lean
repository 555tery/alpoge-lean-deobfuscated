/- Reading edition
Uses a quadratic Taylor remainder to bound errors in the Gaussian integration identity for
finite sums and derives Gaussianity from the exact identity via characteristic functions.
-/

module

public import P.Auxiliary.M.MomentTransferAndEvenMomentBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory

structure BoundedMeasurable (F : ℝ → ℝ) : Prop where
  measurable_coe_real : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure SteinTest (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  shiftDerivation : ∀ x, HasDerivAt f (f' x) x
  bdd : BoundedMeasurable f
  derivativeRegularity : BoundedMeasurable f'
  distBound2 : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem BoundedMeasurable.scale_transfer_props (h : BoundedMeasurable F) (a u : ℝ) : BoundedMeasurable fun x => a * F (u * x) := by
  obtain ⟨measurable_coe_real, B, hB⟩ := h
  exact ⟨by fun_prop, |a| * B, fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB _) (abs_nonneg a))⟩

theorem BoundedMeasurable.integrable_mul_comp {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : BoundedMeasurable F) {X V : Ω → ℝ}
    (hX : Integrable X ν) (hV : Measurable V) : Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨measurable_coe_real, B, hB⟩ := h
  exact hX.mul_bdd (c := B) (measurable_coe_real.comp hV).aestronglyMeasurable (ae_of_all _ fun ω => hB _)

theorem BoundedMeasurable.integrable2 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] (h : BoundedMeasurable F)
    {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.integrable_mul_comp (integrable_const 1) hV

theorem SteinTest.nonneg2 (h : SteinTest f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.distBound2 1 0)

theorem SteinTest.scale_transfer_props (h : SteinTest f f' L) (u : ℝ) :
    SteinTest (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) where
  shiftDerivation x := mul_comm (f' (u * x)) u ▸ (h.shiftDerivation (u * x)).comp x (hasDerivAt_const_mul u)
  bdd := by simpa using h.bdd.scale_transfer_props 1 u
  derivativeRegularity := h.derivativeRegularity.scale_transfer_props u u
  distBound2 x y := by
    rw [← mul_sub, abs_mul, ← sq_abs u]
    refine (mul_le_mul_of_nonneg_left (h.distBound2 _ _) (abs_nonneg u)).trans_eq ?_
    rw [← mul_sub, abs_mul]
    ring

theorem stein_test_sin : SteinTest Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨by fun_prop, 1, Real.abs_sin_le_one⟩, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    fun x y => by simpa using Real.abs_cos_sub_cos_le x y⟩

theorem stein_test_cos : SteinTest Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨by fun_prop, 1, Real.abs_cos_le_one⟩,
    ⟨by fun_prop, 1, fun x => by simpa using Real.abs_sin_le_one x⟩,
    fun x y => by simpa [neg_add_eq_sub, abs_sub_comm y x] using Real.abs_sin_sub_sin_le y x⟩

theorem SteinTest.ev_add_taylor (h : SteinTest f f' L) (v x : ℝ) : |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have shiftDerivation : ∀ y ∈ uIcc v (v + x), HasDerivWithinAt (fun y => f y - y * f' v) (f' y - f' v) (uIcc v (v + x)) y :=
    fun y _ => ((h.shiftDerivation y).sub (hasDerivAt_mul_const (f' v))).hasDerivWithinAt
  have small : ∀ y ∈ uIcc v (v + x), ‖f' y - f' v‖ ≤ L * |x| := fun y hy =>
    (h.distBound2 y v).trans (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hy) h.nonneg2)
  have := (convex_uIcc v (v + x)).norm_image_sub_le_of_norm_hasDerivWithin_le shiftDerivation small left_mem_uIcc right_mem_uIcc
  rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at this
  convert this using 2
  ring
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem SteinTest.stein_error_single (h : SteinTest f f' L) {X V : Ω → ℝ} (hX : HasAllMoments ν X) (hV :
    Measurable V) {c : ℝ} (hc : 0 ≤ c)
    (hMixedMeanZero : ∫ ω, X ω * f (V ω) ∂ν = 0) (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤ L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have hU : Measurable fun ω => V ω + X ω := hV.add hX.measurable_coe_real
  have i₁ := h.bdd.integrable_mul_comp hX.integrable2 hU
  have i₂ := h.bdd.integrable_mul_comp hX.integrable2 hV
  have i₃ := h.derivativeRegularity.integrable_mul_comp (hX.pow 2).integrable2 hV
  have i₄ := (h.derivativeRegularity.integrable2 (ν := ν) hU).const_mul c
  have i₅ := (h.derivativeRegularity.integrable2 (ν := ν) hV).const_mul c
  have i₆ := hX.integrable2.abs.const_mul c
  have split : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, (X ω * f (V ω + X ω) - X ω * f (V ω) - X ω ^ 2 * f' (V ω)) + (c * f' (V ω) - c * f' (V ω + X ω)) ∂ν := by
    rw [integral_add (((i₁.sub' i₂)).sub' i₃) (i₅.sub' i₄), integral_sub (i₁.sub' i₂) i₃,
      integral_sub i₁ i₂, integral_sub i₅ i₄, hMixedMeanZero, var, integral_const_mul, integral_const_mul]
    ring
  rw [split, ← integral_const_mul, ← integral_add (hX.int 3) i₆, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((hX.int 3).add i₆).const_mul L) (ae_of_all _ fun ω => ?_)
  have taylor := mul_le_mul_of_nonneg_left (h.ev_add_taylor (V ω) (X ω)) (abs_nonneg (X ω))
  have distBound2 := mul_le_mul_of_nonneg_left (h.distBound2 (V ω) (V ω + X ω)) hc
  rw [sub_add_cancel_left, abs_neg, ← abs_of_nonneg hc, ← abs_mul, abs_of_nonneg hc, mul_sub] at distBound2
  rw [← abs_mul, ← sq_abs (X ω)] at taylor
  refine (norm_add_le _ _).trans ((add_le_add (le_of_eq_of_le ?_ taylor) distBound2).trans_eq (by ring))
  rw [Real.norm_eq_abs]
  congr 1
  ring

theorem SteinTest.val_sum_le_log_card (h : SteinTest f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ} (hX : ∀ j, HasAllMoments ν (X j))
    {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) (hMixedMeanZero : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν = c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hU : HasAllMoments ν fun ω => ∑ i, X i ω := .sum2 _ fun j _ => hX j
  have split : ∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν = ∑ j, ∫ ω, X j ω * f (∑ i, X i ω) ∂ν := by
    rw [← integral_finsetSum _ fun j _ => h.bdd.integrable_mul_comp (hX j).integrable2 hU.measurable_coe_real]
    simp only [Finset.sum_mul]
  rw [split, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa only [sub_add_cancel] using h.stein_error_single (hX j) (hU.sub2 (hX j)).measurable_coe_real (hc j) (hMixedMeanZero j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_exp_eq_cos_add_sin {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) : ∫ x, g x * exp (s * x * I) ∂μ =
    (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  have i₁ : Integrable (fun x => ((g x * Real.cos (s * x) : ℝ) : ℂ)) μ :=
    ((stein_test_cos.scale_transfer_props s).bdd.integrable_mul_comp hg measurable_id').ofReal
  have i₂ : Integrable (fun x => ((g x * Real.sin (s * x) : ℝ) : ℂ)) μ :=
    ((stein_test_sin.scale_transfer_props s).bdd.integrable_mul_comp hg measurable_id').ofReal
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add i₁ (i₂.mul_const I)]
  congr 1
  ext x
  rw [exp_mul_I]
  simp
  ring

private theorem has_deriv_at_char_fun_of_stein (int : Integrable id μ)
    (hSteinIdentity : ∀ f f' L, SteinTest f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have lp : MemLp id (1 : ℕ) μ := by simpa using memLp_one_iff_integrable.2 int
  have shiftDerivation := ((contDiff_charFun lp).differentiable (by simp) s).hasDerivAt
  have val := iteratedDeriv_charFun (t := s) lp
  have char := integral_mul_exp_eq_cos_add_sin (μ := μ) (integrable_const 1) s
  have hIntAtS := integral_mul_exp_eq_cos_add_sin int s
  have cos := hSteinIdentity _ _ _ (stein_test_cos.scale_transfer_props s)
  have sin := hSteinIdentity _ _ _ (stein_test_sin.scale_transfer_props s)
  simp only [iteratedDeriv_one, pow_one] at val
  simp only [ofReal_one, one_mul, ← charFun_apply_real] at char
  simp only [id] at hIntAtS
  rw [integral_const_mul, integral_neg] at cos
  rw [integral_const_mul] at sin
  rw [val, hIntAtS, cos, sin] at shiftDerivation
  convert shiftDerivation using 1
  rw [char]
  push_cast
  linear_combination -(c * s * (∫ x, Real.cos (s * x) ∂μ : ℝ)) * I_mul_I

theorem eq_gaussian_of_stein_identity (int : Integrable id μ)
    (hSteinIdentity : ∀ f f' L, SteinTest f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) : μ = gaussianReal 0 c := by
  have factor : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (c * s ^ 2 / 2)) (exp (c * s ^ 2 / 2) * (c * s)) s := fun s => by
    have := ((((hasDerivAt_pow 2 (s : ℂ)).const_mul (c : ℂ)).div_const 2).cexp).comp_ofReal
    convert this using 1
    simp
    ring
  have flat : ∀ s : ℝ, HasDerivAt (fun s : ℝ => charFun μ s * exp (c * s ^ 2 / 2)) 0 s := fun s => by
    convert (has_deriv_at_char_fun_of_stein int hSteinIdentity s).mul (factor s) using 1
    ring
  refine Measure.ext_of_charFun (funext fun s => ?_)
  have const := is_const_of_deriv_eq_zero (fun s => (flat s).differentiableAt) (fun s => (flat s).deriv) s 0
  simp only [charFun_zero, probReal_univ, ofReal_one, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div, exp_zero, mul_one] at const
  rw [charFun_gaussianReal, eq_inv_of_mul_eq_one_left const, ← exp_neg]
  simp
end Char

end AuxiliaryTheory
