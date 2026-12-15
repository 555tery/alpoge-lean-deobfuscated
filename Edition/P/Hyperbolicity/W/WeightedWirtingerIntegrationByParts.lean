/- Reading edition
Establishes integration by parts for Wirtinger derivatives against an exponential weight,
with a compactly supported smooth factor and the derivative correction from the weight.
-/

import P.Hyperbolicity.P.PlurisubharmonicHormanderFramework

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.WeightedWirtingerAdjoint

open ArithmeticCore.Hyperbolic2

variable {n : ℕ}

theorem weighted_wirtinger_integration_by_parts {φ : ComplexVec n → ℝ} {A G : ComplexVec n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (hACompact : HasCompactSupport A) (hG : ContDiff ℝ ∞ G) (u : ComplexVec n) :
    ∫ y, (exists_conjugating A y u - exists_conjugating (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * (Real.exp (-φ y) : ℂ) =
      -∫ y, A y * conj (wirtingerDbar G y u) * (Real.exp (-φ y) : ℂ) := by
  set W : ComplexVec n → ℂ := fun y => ((Real.exp (-φ y) : ℝ) : ℂ) with hW
  set F : ComplexVec n → ℂ := fun y => A y * W y with hF
  set g : ComplexVec n → ℂ := fun y => conjCLE (G y) with hg
  have hDiff5 : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasFDerivAt
  have hDerivativeSpec : ∀ y, HasFDerivAt W (ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y))) y := fun y =>
    ofRealCLM.hasFDerivAt.comp y ((hDiff5 y).neg.exp)
  have hAH : ∀ y, HasFDerivAt A (fderiv ℝ A y) y := fun y =>
    (hA.differentiable (by simp) y).hasFDerivAt
  have hCard : ∀ y, HasFDerivAt F (A y • ofRealCLM.comp (Real.exp (-φ y) • -(fderiv ℝ φ y)) +
      W y • fderiv ℝ A y) y := fun y => (hAH y).mul (hDerivativeSpec y)
  have hgh : ∀ y, HasFDerivAt g ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ G y)) y := fun y =>
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y ((hG.differentiable (by simp) y).hasFDerivAt)
  have hφc : ∀ y v, fderiv ℝ (fun z => (φ z : ℂ)) y v = (fderiv ℝ φ y v : ℂ) := fun y v => by
    have h : HasFDerivAt (fun z => (φ z : ℂ)) (ofRealCLM.comp (fderiv ℝ φ y)) y :=
      ofRealCLM.hasFDerivAt.comp y (hDiff5 y)
    rw [h.fderiv]; rfl
  have hDetNe6 : ∀ y v, fderiv ℝ F y v = fderiv ℝ A y v * W y - A y * (fderiv ℝ φ y v : ℂ) * W y := by
    intro y v; rw [(hCard y).fderiv]; simp [hW]; ring
  have third_joint_of_generation_and_bounds : ∀ y v, fderiv ℝ g y v = conj (fderiv ℝ G y v) := by
    intro y v; rw [(hgh y).fderiv]; simp
  have hDense : ContDiff ℝ ∞ W := ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg)
  have hDiff : ContDiff ℝ ∞ F := hA.mul hDense
  have hgd : ContDiff ℝ ∞ g := (conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hG
  have hFc : HasCompactSupport F := hACompact.mul_right
  have hFControl : Continuous (fderiv ℝ F) := hDiff.continuous_fderiv (by simp)
  have hInvNotRange : Continuous (fderiv ℝ g) := hgd.continuous_fderiv (by simp)
  have hIntByParts2 : ∀ v, ∫ y, F y * fderiv ℝ g y v = -∫ y, fderiv ℝ F y v * g y := fun v =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hFControl.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right))
      ((hDiff.continuous.mul (hInvNotRange.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right)
      ((hDiff.continuous.mul hgd.continuous).integrable_of_hasCompactSupport hFc.mul_right)
      (fun x _ => (hCard x).differentiableAt) (fun x _ => (hgh x).differentiableAt)
  have e1 : ∀ y, (exists_conjugating A y u - exists_conjugating (fun z => (φ z : ℂ)) y u * A y) * conj (G y) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (fderiv ℝ F y u * g y - I * (fderiv ℝ F y (I • u) * g y)) / 2 := by
    intro y; simp only [exists_conjugating, hφc, hDetNe6, hg, hW, conjCLE_apply]; ring
  have e2 : ∀ y, A y * conj (wirtingerDbar G y u) * ((Real.exp (-φ y) : ℝ) : ℂ) =
      (F y * fderiv ℝ g y u - I * (F y * fderiv ℝ g y (I • u))) / 2 := by
    intro y; simp only [wirtingerDbar, third_joint_of_generation_and_bounds, hF, hW, map_div₀, map_add, map_mul, conj_I, map_ofNat]; ring
  have one_le_I_two : ∀ v, Integrable (fun y => fderiv ℝ F y v * g y) :=  fun v =>
    ((hFControl.clm_apply continuous_const).mul hgd.continuous).integrable_of_hasCompactSupport
        ((hFc.fderiv_apply (𝕜 := ℝ) v).mul_right)
  have alpha_add_three_le_two_pow_I_two : ∀ v, Integrable (fun y => F y * fderiv ℝ g y v) := fun v =>
    (hDiff.continuous.mul (hInvNotRange.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hFc.mul_right
  simp_rw [e1, e2]
  rw [integral_div, integral_div, integral_sub (one_le_I_two u) ((one_le_I_two _).const_mul I),
    integral_sub (alpha_add_three_le_two_pow_I_two u) ((alpha_add_three_le_two_pow_I_two _).const_mul I), integral_const_mul, integral_const_mul, hIntByParts2, hIntByParts2]
  ring

end ArithmeticCore.Hyperbolic2.WeightedWirtingerAdjoint
