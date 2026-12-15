/- Reading edition
Establishes periodicity, strip differentiability and growth estimates for sine products
and regularized Weierstrass coordinates, then combines them to control the auxiliary
polynomial expression.
-/

import Mathlib
import P.AdditionalResults.A.AuxiliaryFunctionAnalyticReduction
import P.AdditionalResults.R.ReducedLatticeWeierstrassEstimates
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A Complex

lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_cos_le_exp_abs_im2 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma norm_sq_sin_eq_sin_sq_add_sinh_sq (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma two_norm_le_norm_sin_pi_mul (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have hPiMulSplit : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := norm_sq_sin_eq_sin_sq_add_sinh_sq (Real.pi * w.re) (Real.pi * w.im)
  rw [← hPiMulSplit] at hsq
  have hpi := Real.pi_pos
  have hPiGtThree : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have hSinhBound : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have hSinSq : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have hSinhSq : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) hSinhBound 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma sin_pi_lower_of_dist_int (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := two_norm_le_norm_sin_pi_mul (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma norm_sin_pi_mul_le_exp_mul_norm (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := norm_cos_le_exp_abs_im2 ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section EquationsCompatible

variable (L : PeriodPair)

lemma periods_ne_zero (hL : IsReduced3 L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma half_le_reduced_ratio_im (hL : IsReduced3 L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma one_le_quadratic_form2 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma one_le_norm_reduced_lattice_vector (hL : IsReduced3 L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := one_le_quadratic_form2 a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def Good (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma reduced_ratio_separation (hL : IsReduced3 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : Good ℓ (L.ω₂ / L.ω₁) := by
  have hi := half_le_reduced_ratio_im L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := one_le_norm_reduced_lattice_vector L hL a b h

lemma inverse_ratio_separation (hL : IsReduced3 L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    Good ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, hPeriodSpec⟩ := periods_ne_zero L hL
  have hi := half_le_reduced_ratio_im L hL
  set τ := L.ω₂ / L.ω₁ with hTauDef2
  have hTauNe : τ ≠ 0 := div_ne_zero hPeriodSpec n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [hTauDef2, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr hTauNe
  have hReSqLe : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have hMapAux4 : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := one_le_norm_reduced_lattice_vector L hL b a h.symm
    have hNormTauPos : 0 < ‖τ‖ := norm_pos_iff.mpr hTauNe
    rw [div_le_div_iff₀ (by linarith) hNormTauPos]
    nlinarith

lemma mem_lattice_iff_first_period_mul (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma mem_lattice_iff_second_period_mul (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end EquationsCompatible

section Blocks

variable {l : ℂ} (Λ : PeriodData l)

lemma coordinate_period_lattice_properties (i : Fin 4) :
    Λ.periodVector i ≠ 0 ∧
    (∀ z, z ∈ (Λ.matrixBlock i).lattice ↔ ∃ a b : ℤ, z = Λ.periodVector i * (a + b * periodRatios Λ i)) ∧
    ‖(Λ.matrixBlock i).ω₁‖ ≤ ‖Λ.periodVector i‖ ∧ IsReduced3 (Λ.matrixBlock i) := by
  have r1 := Λ.assemble_reconstruction_input
  have r2 := Λ.latticeRelation
  obtain ⟨a1, a2⟩ := periods_ne_zero _ r1
  obtain ⟨b1, b2⟩ := periods_ne_zero _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have rho_inv_mul_rho : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1), one_mul] at this; exact this
  fin_cases i <;> simp only [PeriodData.periodVector, PeriodData.matrixBlock, periodRatios] <;> norm_num
  · exact ⟨a1, mem_lattice_iff_first_period_mul _ a1, r1⟩
  · exact ⟨a2, mem_lattice_iff_second_period_mul _ a2, m1, r1⟩
  · exact ⟨b1, mem_lattice_iff_first_period_mul _ b1, r2⟩
  · exact ⟨b2, mem_lattice_iff_second_period_mul _ b2, rho_inv_mul_rho, r2⟩

lemma periodRatio_growth (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : Good ℓ (periodRatios Λ i) := by
  fin_cases i <;> simp only [periodRatios] <;> norm_num
  · exact reduced_ratio_separation _ Λ.assemble_reconstruction_input ℓ hℓ
  · exact inverse_ratio_separation _ Λ.assemble_reconstruction_input ℓ hℓ h1
  · exact reduced_ratio_separation _ Λ.latticeRelation ℓ hℓ
  · exact inverse_ratio_separation _ Λ.latticeRelation ℓ hℓ h2

lemma coordinate_ratio_im_ne_zero (i : Fin 4) : (periodRatios Λ i).im ≠ 0 := by
  have := periodRatio_growth Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : PeriodData l)

lemma card_symmetric_int_interval (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma abs_index_mul_im_le_of_mem (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)) :
    |(k : ℝ) * (periodRatios Λ i).im| ≤ A.lambdaVar ℓ + 2 := by
  have hI : 0 < |(periodRatios Λ i).im| := abs_pos.mpr (coordinate_ratio_im_ne_zero Λ i)
  have hY : 0 ≤ A.lambdaVar ℓ + 2 := by unfold A.lambdaVar; positivity
  have hK : ((A.stripRegion Λ ℓ i : ℕ) : ℝ) ≤ (A.lambdaVar ℓ + 2) / |(periodRatios Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.stripRegion Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(periodRatios Λ i).im| ≤ (A.lambdaVar ℓ + 2) / |(periodRatios Λ i).im| * |(periodRatios Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.lambdaVar ℓ + 2 := by field_simp

lemma mem_interval_of_abs_mul_im_lt (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (periodRatios Λ i).im| < A.lambdaVar ℓ + 2) :
    b ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i) := by
  have hI : 0 < |(periodRatios Λ i).im| := abs_pos.mpr (coordinate_ratio_im_ne_zero Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.stripRegion Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma strip_bound (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : Good ℓ (periodRatios Λ i)) :
    (2 * A.stripRegion Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.lambdaVar ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(periodRatios Λ i).im| := abs_pos.mpr (coordinate_ratio_im_ne_zero Λ i)
  have hY : 0 ≤ A.lambdaVar ℓ + 2 := by unfold A.lambdaVar; positivity
  have hK : ((A.stripRegion Λ ℓ i : ℕ) : ℝ) ≤ (A.lambdaVar ℓ + 2) / |(periodRatios Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.lambdaVar ℓ + 2) / |(periodRatios Λ i).im| ≤ (A.lambdaVar ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hNineLe : 9 ≤ A.lambdaVar ℓ := by
    unfold A.lambdaVar; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma sine_product_add_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    sineProduct Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)).card * sineProduct Λ ℓ i ζ := by
  unfold sineProduct
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * periodRatios Λ i) = (Real.pi : ℂ) * (ζ - k * periodRatios Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma sine_product_sq_add_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    sineProduct Λ ℓ i (ζ + 1) ^ 2 = sineProduct Λ ℓ i ζ ^ 2 := by
  rw [sine_product_add_one, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma mem_lattice2 (i : Fin 4) : Λ.periodVector i ∈ (Λ.matrixBlock i).lattice :=
  ((coordinate_period_lattice_properties Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma regularized_x_add_one (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : xLeft Λ ℓ i (ζ + 1) = xLeft Λ ℓ i ζ := by
  have hLatticeFact := mem_lattice2 Λ i
  have e : Λ.periodVector i * (ζ + 1) = Λ.periodVector i * ζ + Λ.periodVector i := by ring
  have hiff : Λ.periodVector i * (ζ + 1) ∈ (Λ.matrixBlock i).lattice ↔ Λ.periodVector i * ζ ∈ (Λ.matrixBlock i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h hLatticeFact, fun h => Submodule.add_mem _ h hLatticeFact⟩
  unfold xLeft
  by_cases h : Λ.periodVector i * ζ ∈ (Λ.matrixBlock i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => sineProduct Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)).card * sineProduct Λ ℓ i z :=
      funext fun z => sine_product_add_one Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, sine_product_sq_add_one]
    unfold PeriodData.shiftedWeierstrassX3
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.matrixBlock i) (Λ.periodVector i * ζ) ⟨_, hLatticeFact⟩]

end Factors

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

theorem auxiliary_factors_periodic : CyclicIsogenyBounds.PeriodMethod.A.SineAndRegularizedXPeriodicity := fun l Λ ℓ i ζ =>
  ⟨sine_product_sq_add_one Λ ℓ i ζ, regularized_x_add_one Λ ℓ i ζ⟩

theorem AuxiliaryFunctionEstimates.sine_factor_count_of_ratio_bounds (h2f : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds) : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioAndSineFactorBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hEllLarge
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := periodRatio_growth Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, strip_bound Λ ℓ H.hEllLarge i hg⟩

theorem AuxiliaryFunctionEstimates.sine_product_lower_of_ratio_bounds (h2f : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds) : CyclicIsogenyBounds.PeriodMethod.A.SineProductLowerBoundNearHalf := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hEllLarge
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := periodRatio_growth Λ ℓ (by linarith) t1 t2 i
  have hc := strip_bound Λ ℓ H.hEllLarge i hg
  have hEllPos : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatios Λ i))‖ := by
    intro k _
    have h2 := sin_pi_lower_of_dist_int (ζ - k * periodRatios Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * periodRatios Λ i =
          2 * (1 / 2 - (n + k * periodRatios Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * periodRatios Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * periodRatios Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * periodRatios Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold sineProduct
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatios Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [card_symmetric_int_interval] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A

lemma eval_embedded_x_polynomial_eq_sum {l : ℂ} (Λ : PeriodData l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.energy z) (embedXVariables (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.shiftedWeierstrassX3 i (z i) ^ (m i) := by
  rw [embedXVariables, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

theorem auxiliary_function_factorization : CyclicIsogenyBounds.PeriodMethod.A.AuxiliaryFunctionFactorization := by
  intro l Λ ℓ F t s hdeg hParam
  rw [eval_embedded_x_polynomial_eq_sum, Finset.mul_sum, auxiliaryFunction]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ CyclicIsogenyBounds.PeriodMethod.leftKer ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdeg i).le
  rw [xLeft, if_neg (hParam i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A Filter Topology

section AuxEstimates

variable {l : ℂ} (Λ : PeriodData l) (ℓ : ℕ) (i : Fin 4)

lemma sine_product_differentiable : Differentiable ℂ (sineProduct Λ ℓ i) := by
  unfold sineProduct; fun_prop

lemma sine_product_zero_at_lattice_in_strip (zeta7 : ℂ) (h : Λ.periodVector i * zeta7 ∈ (Λ.matrixBlock i).lattice) (hI : |zeta7.im| < A.lambdaVar ℓ + 2) :
    sineProduct Λ ℓ i zeta7 = 0 := by
  obtain ⟨a, b, hab⟩ := ((coordinate_period_lattice_properties Λ i).2.1 _).mp h
  have hz : zeta7 = a + b * periodRatios Λ i := mul_left_cancel₀ (coordinate_period_lattice_properties Λ i).1 hab
  have hb := mem_interval_of_abs_mul_im_lt Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold sineProduct
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * periodRatios Λ i - b * periodRatios Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma eventually_avoid_other_lattice_points (zeta7 : ℂ) : ∀ᶠ ζ in 𝓝 zeta7,
    Λ.periodVector i * ζ ∉ ((Λ.matrixBlock i).lattice : Set ℂ) \ {Λ.periodVector i * zeta7} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.matrixBlock i).compl_lattice_sdiff_singleton_mem_nhds (Λ.periodVector i * zeta7))

lemma regularized_x_differentiable_in_strip (zeta7 : ℂ) (hI : |zeta7.im| < A.lambdaVar ℓ + 2) : DifferentiableAt ℂ (xLeft Λ ℓ i) zeta7 := by
  have hϖ := (coordinate_period_lattice_properties Λ i).1
  by_cases h : Λ.periodVector i * zeta7 ∈ (Λ.matrixBlock i).lattice
  · have hS0 := sine_product_zero_at_lattice_in_strip Λ ℓ i zeta7 h hI
    have heq : xLeft Λ ℓ i =ᶠ[𝓝 zeta7] fun ζ => (dslope (sineProduct Λ ℓ i) zeta7 ζ) ^ 2 / Λ.periodVector i ^ 2 *
        ((Λ.periodVector i * ζ - Λ.periodVector i * zeta7) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.matrixBlock i) (Λ.periodVector i * zeta7) (Λ.periodVector i * ζ) + 1 -
          (Λ.periodVector i * ζ - Λ.periodVector i * zeta7) ^ 2 / (Λ.periodVector i * zeta7) ^ 2) -
        sineProduct Λ ℓ i ζ ^ 2 * (CyclicIsogenyBounds.legendreA2Coeff l / 3) := by
      filter_upwards [eventually_avoid_other_lattice_points Λ i zeta7] with ζ hζ
      by_cases hz : ζ = zeta7
      · subst hz
        rw [xLeft, if_pos h, dslope_same, hS0]
        simp
      · have hNonzero : Λ.periodVector i * ζ ≠ Λ.periodVector i * zeta7 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.periodVector i * ζ ∉ (Λ.matrixBlock i).lattice := fun hm => hζ ⟨hm, hNonzero⟩
        rw [xLeft, if_neg hn]
        have hWeierstrassEq := (Λ.matrixBlock i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.periodVector i * zeta7) h (Λ.periodVector i * ζ)
        rw [if_neg hNonzero] at hWeierstrassEq
        have hDslope := sub_smul_dslope (sineProduct Λ ℓ i) zeta7 ζ
        rw [hS0, sub_zero, smul_eq_mul] at hDslope
        simp only [PeriodData.shiftedWeierstrassX3]
        rw [← hWeierstrassEq, ← hDslope]
        field_simp
    rw [heq.differentiableAt_iff]
    have hDslopeDiff : DifferentiableAt ℂ (dslope (sineProduct Λ ℓ i) zeta7) zeta7 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (sine_product_differentiable Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.matrixBlock i) (Λ.periodVector i * zeta7))
        (Λ.periodVector i * zeta7) := ((Λ.matrixBlock i).analyticAt_weierstrassPExcept _).differentiableAt
    have hLinDiff : DifferentiableAt ℂ (fun ζ : ℂ => Λ.periodVector i * ζ) zeta7 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.matrixBlock i) (Λ.periodVector i * zeta7) (Λ.periodVector i * ζ)) zeta7 :=
      hP.comp zeta7 hLinDiff
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.periodVector i * ζ - Λ.periodVector i * zeta7) ^ 2) zeta7 :=
      (hLinDiff.sub_const _).pow 2
    exact (((hDslopeDiff.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((sine_product_differentiable Λ ℓ i zeta7).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 zeta7, Λ.periodVector i * ζ ∉ ((Λ.matrixBlock i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.matrixBlock i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : xLeft Λ ℓ i =ᶠ[𝓝 zeta7] fun ζ => sineProduct Λ ℓ i ζ ^ 2 * Λ.shiftedWeierstrassX3 i (Λ.periodVector i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold xLeft; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.matrixBlock i)) (Λ.periodVector i * zeta7) :=
      (Λ.matrixBlock i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.matrixBlock i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [PeriodData.shiftedWeierstrassX3]
    exact ((sine_product_differentiable Λ ℓ i zeta7).pow 2).mul
      ((hP.comp zeta7 (differentiableAt_id.const_mul _)).sub_const _)

end AuxEstimates

lemma legendre_shift_norm_le {l : ℂ} (Λ : PeriodData l) : ‖CyclicIsogenyBounds.legendreA2Coeff l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (CyclicIsogenyBounds.legendreA2Coeff l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.eval_L1
    have hf : CyclicIsogenyBounds.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [CyclicIsogenyBounds.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [ad_cube_zero_real_cast] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have hWNonneg20 : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := CyclicIsogenyBounds.PeriodMethod.lattice_cube_sum_bound Λ.L1 Λ.assemble_reconstruction_input
  have hMinNorm := (CyclicIsogenyBounds.PeriodMethod.lattice_norm_lower_bound2 Λ.L1 Λ.assemble_reconstruction_input).2
  have hInvPowBound : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (periods_ne_zero _ Λ.assemble_reconstruction_input).1) (hMinNorm w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have hSummable : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hInvPowBound hSummable
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum hInvPowBound hs1 hSummable
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : CyclicIsogenyBounds.legendreA2Coeff l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have hPowFour : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : CyclicIsogenyBounds.legendreA2Coeff l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : PeriodData l) (ℓ : ℕ) (i : Fin 4)

lemma norm_sin_pi_add_int (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma norm_sin_le_exp (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatios Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2)) := by
  refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * periodRatios Λ i)).im = Real.pi * (ζ.im - k * (periodRatios Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := abs_index_mul_im_le_of_mem Λ ℓ i k hk
  have := abs_sub ζ.im (k * (periodRatios Λ i).im)
  nlinarith [Real.pi_pos]

lemma sine_product_norm_le (ζ : ℂ) :
    ‖sineProduct Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))) := by
  unfold sineProduct
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => norm_sin_le_exp Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, card_symmetric_int_interval, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma sine_product_norm_le_near_lattice (ζ zeta7 : ℂ) (h0 : Λ.periodVector i * zeta7 ∈ (Λ.matrixBlock i).lattice)
    (hI0 : |zeta7.im| < A.lambdaVar ℓ + 2) (hd : ‖ζ - zeta7‖ ≤ 1 / 2) :
    ‖sineProduct Λ ℓ i ζ‖ ≤
      30 * ‖ζ - zeta7‖ * Real.exp ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((coordinate_period_lattice_properties Λ i).2.1 _).mp h0
  have hz : zeta7 = a + b * periodRatios Λ i := mul_left_cancel₀ (coordinate_period_lattice_properties Λ i).1 hab
  have hb := mem_interval_of_abs_mul_im_lt Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.lambdaVar; positivity)
  unfold sineProduct
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * periodRatios Λ i))‖ ≤ 30 * ‖ζ - zeta7‖ := by
    have e : ζ - b * periodRatios Λ i = (ζ - zeta7) + a := by rw [hz]; ring
    rw [e, norm_sin_pi_add_int]
    refine (norm_sin_pi_mul_le_exp_mul_norm _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have hExpTwoLe : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - zeta7)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * periodRatios Λ i))‖ ≤
        Real.exp ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.stripRegion Λ ℓ i : ℤ)) (A.stripRegion Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => norm_sin_le_exp Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.stripRegion Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, card_symmetric_int_interval]; rfl
      _ ≤ B ^ (2 * A.stripRegion Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - zeta7‖ * Real.exp ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma regularized_x_norm_le_off_lattice (ζ : ℂ) (hI : |ζ.im| ≤ A.lambdaVar ℓ + 3 / 2) (hn : Λ.periodVector i * ζ ∉ (Λ.matrixBlock i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.matrixBlock i).ω₂ / (Λ.matrixBlock i).ω₁‖ ≤ ℓ) :
    ‖xLeft Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2)))) *
      (900 * ‖(Λ.matrixBlock i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.matrixBlock i).ω₁‖⁻¹ ^ 2 +
        ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3) := by
  obtain ⟨hϖ, hOmegaProp, hPeriodBound, hReduced⟩ := coordinate_period_lattice_properties Λ i
  set L := Λ.matrixBlock i with hL
  set ϖ := Λ.periodVector i with hUniformizerDef
  set P := (2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2)) with hPEq
  set W := ‖L.ω₁‖⁻¹ with hW
  have hOmega1NormPos : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (periods_ne_zero L hReduced).1
  have hWNonneg20 : 0 ≤ W := by positivity
  have hInvNormLe : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ hOmega1NormPos hPeriodBound
  have hVarpi2 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, hInfDistEq⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with hzDef
  have hzNe : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have hzMinimal : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [hInfDistEq, dist_eq_norm, dist_eq_norm] at h1
    rw [hzDef, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := CyclicIsogenyBounds.PeriodMethod.weierstrass_p_principal_part_bound L hReduced z hzNe hzMinimal
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [hzDef]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.shiftedWeierstrassX3 i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3) := by
    unfold PeriodData.shiftedWeierstrassX3
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - CyclicIsogenyBounds.legendreA2Coeff l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have hWpTriangle : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have hMaxBound : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := sine_product_norm_le Λ ℓ i ζ
  rw [← hPEq] at hS
  have hS2 : ‖sineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have hProdSqBound : ‖sineProduct Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hzNe) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖sineProduct Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set zeta7 := y / ϖ with hQuotDef2
      have hy0 : ϖ * zeta7 = y := by rw [hQuotDef2]; field_simp
      have hd : ‖ζ - zeta7‖ = ‖z‖ / ‖ϖ‖ := by
        rw [hzDef, ← hy0, ← mul_sub, norm_mul]; field_simp
      have hDistLtHalf : ‖ζ - zeta7‖ < 1 / 2 := by rw [hd, div_lt_iff₀ hVarpi2]; linarith
      have hI0 : |zeta7.im| < A.lambdaVar ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - zeta7)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub zeta7.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have hLatticeAux2 := sine_product_norm_le_near_lattice Λ ℓ i ζ zeta7 (by rw [hy0]; exact hy) hI0 hDistLtHalf.le
      rw [← hPEq] at hLatticeAux2
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - zeta7‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - zeta7‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr hzNe) hVarpi2
      have : ‖sineProduct Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖sineProduct Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - zeta7‖⁻¹ = ‖sineProduct Λ ℓ i ζ‖ * ‖ζ - zeta7‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - zeta7‖ * Real.exp P = 30 * Real.exp P * ‖ζ - zeta7‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold xLeft
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖sineProduct Λ ℓ i ζ‖ ^ 2 * ‖Λ.shiftedWeierstrassX3 i (ϖ * ζ)‖
      ≤ ‖sineProduct Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3)) := by gcongr
    _ = ‖sineProduct Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖sineProduct Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖CyclicIsogenyBounds.legendreA2Coeff l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A Filter Topology

lemma sine_product_exponent_le (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma regularized_x_prefactor_le_exp (ℓ W hWLe3 A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (hHeightNonneg19 : 0 ≤ hWLe3) (hExpBound16 : hWLe3 ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * hWLe3 ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have hQLower : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have hWSqLeQ : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hPowFour : hWLe3 ^ 4 ≤ Q := by
    calc hWLe3 ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ hHeightNonneg19 hExpBound16 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hEllSqLe : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have hWSqNonneg : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have hAThirdLe : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates Filter Topology

theorem AuxiliaryFunctionEstimates.auxiliary_factor_growth_bound (hInvPeriod : CyclicIsogenyBounds.PeriodMethod.A.InverseFirstPeriodBounds) (h2f : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds) : CyclicIsogenyBounds.PeriodMethod.A.RegularizedXAndSineStripBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hEllLarge
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := hInvPeriod l Λ ℓ K1 ι l1 r H
  have hg := periodRatio_growth Λ ℓ (by linarith) t1 t2 i
  have hc := strip_bound Λ ℓ H.hEllLarge i hg
  have hRatioLe : ‖(Λ.matrixBlock i).ω₂ / (Λ.matrixBlock i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [PeriodData.matrixBlock] using t1 | simpa [PeriodData.matrixBlock] using t2
  have hInvNormLe2 : ‖(Λ.matrixBlock i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [PeriodData.matrixBlock] using e1 | simpa [PeriodData.matrixBlock] using e2
  have hY : 100 ≤ A.lambdaVar ℓ := by
    unfold A.lambdaVar; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := regularized_x_prefactor_le_exp ℓ _ _ _ hl (by positivity) hInvNormLe2 (by positivity) e1 (legendre_shift_norm_le Λ)
  have hϖ := (coordinate_period_lattice_properties Λ i).1
  refine ⟨fun ζ hζ => (regularized_x_differentiable_in_strip Λ ℓ i ζ (by have : |ζ.im| ≤ A.lambdaVar ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := sine_product_norm_le Λ ℓ i ζ
    have hN := sine_product_exponent_le ℓ (A.lambdaVar ℓ) (A.stripRegion Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖sineProduct Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.lambdaVar ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (regularized_x_differentiable_in_strip Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖xLeft Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖xLeft Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.periodVector i * z ∉ ((Λ.matrixBlock i).lattice : Set ℂ) \ {Λ.periodVector i * ζ} :=
      nhdsWithin_le_nhds (eventually_avoid_other_lattice_points Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.lambdaVar ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.lambdaVar ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z hNonzero hnl hMapAux4
    have hn : Λ.periodVector i * z ∉ (Λ.matrixBlock i).lattice :=
      fun hm => hnl ⟨hm, fun he => hNonzero (mul_left_cancel₀ hϖ he)⟩
    have hb := regularized_x_norm_le_off_lattice Λ ℓ i z hMapAux4.le hn (by linarith) hRatioLe
    have hN := sine_product_exponent_le ℓ (A.lambdaVar ℓ) (A.stripRegion Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) hMapAux4.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|z.im| + A.lambdaVar ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.stripRegion Λ ℓ i + 1) * (Real.pi * (|z.im| + A.lambdaVar ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end CyclicIsogenyBounds.PeriodMethod

namespace CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A Filter Topology

section constrainedValue

variable {l : ℂ} (Λ : PeriodData l) (ℓ : ℕ)

lemma norm_eval_le_monomial_bound (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.periodVector i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := periods_ne_zero _ Λ.assemble_reconstruction_input
  obtain ⟨b1, b2⟩ := periods_ne_zero _ Λ.latticeRelation
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.assemble_reconstruction_input.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have rho_inv_mul_rho : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.latticeRelation.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1), one_mul] at this; exact this
  have hOmegaNormLe : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (CyclicIsogenyBounds.PeriodMethod.lattice_norm_lower_bound2 Λ.L2 Λ.latticeRelation).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.hOmegaOne2.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : etaOfScale Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have hDPos : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |etaOfScale Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ hDPos]
    linarith
  have hM01 := hM 0 1
  have hM11 := hM 1 1
  fin_cases i <;> simp only [ev, PeriodData.periodVector, PeriodData.periodVector3, PeriodData.periodGraphMatrix] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr b2
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma coordinate_argument_im_le (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(seq2 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := norm_eval_le_monomial_bound Λ ℓ hM hℓ i
  have e : (seq2 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.periodVector i)).im := by
    simp only [seq2]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.periodVector i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.periodVector i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.periodVector i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.periodVector i)).im
  linarith

lemma auxiliary_composition_differentiable (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (xLeft Λ ℓ i) (seq2 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => auxiliaryFunction Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => seq2 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold seq2; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => sineProduct Λ ℓ i (seq2 Λ ℓ i (g y) (h y))) x :=
    fun i => (sine_product_differentiable Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => xLeft Λ ℓ i (seq2 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold auxiliaryFunction
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma card_support_le_pow_of_degreeOf_lt (F : MvPolynomial (Fin 4) ℤ) (hdeg : ∀ i, F.degreeOf i < leftKer ℓ) :
    F.support.card ≤ leftKer ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (leftKer ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (hdeg i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma auxiliary_monomial_sum_bound (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (leftKer ℓ ^ 4 : ℝ) * 2 ^ Compat ℓ * Real.exp (71 * ℓ * A.lambdaVar ℓ ^ 2) ^ (4 * leftKer ℓ) ≤ hSqLeCube ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hPowLe : leftKer ℓ ^ 4 ≤ 2 ^ Compat ℓ := by
    calc leftKer ℓ ^ 4 = ℓ ^ 56 := by unfold leftKer; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ Compat ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold Compat leftKer
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have hFourthPowLe : (leftKer ℓ ^ 4 : ℝ) ≤ 2 ^ Compat ℓ := by exact_mod_cast hPowLe
  have h2 : (2 : ℝ) ^ Compat ℓ ≤ Real.exp (Compat ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.lambdaVar ℓ ^ 2) ^ (4 * leftKer ℓ) =
      Real.exp ((4 * leftKer ℓ : ℕ) * (71 * ℓ * A.lambdaVar ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, hSqLeCube]
  calc (leftKer ℓ ^ 4 : ℝ) * 2 ^ Compat ℓ * Real.exp ((4 * leftKer ℓ : ℕ) * (71 * ℓ * A.lambdaVar ℓ ^ 2))
      ≤ Real.exp (Compat ℓ) * Real.exp (Compat ℓ) * Real.exp ((4 * leftKer ℓ : ℕ) * (71 * ℓ * A.lambdaVar ℓ ^ 2)) := by
        have hA : (leftKer ℓ ^ 4 : ℝ) * 2 ^ Compat ℓ ≤ Real.exp (Compat ℓ) * Real.exp (Compat ℓ) :=
          mul_le_mul (hFourthPowLe.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * Compat ℓ + (4 * leftKer ℓ : ℕ) * (71 * ℓ * A.lambdaVar ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (rho2 ℓ * Compat ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold rho2 A.lambdaVar Compat leftKer
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end constrainedValue

end CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.PeriodMethod.AuxiliaryFunctionEstimates Filter Topology

theorem AuxiliaryFunctionEstimates.auxiliary_function_analytic_bounds (hInvPeriod : CyclicIsogenyBounds.PeriodMethod.A.InverseFirstPeriodBounds) (h2f : CyclicIsogenyBounds.PeriodMethod.A.PeriodRatioBounds) (h2g : CyclicIsogenyBounds.PeriodMethod.A.PeriodMatrixEntryBound) :
    CyclicIsogenyBounds.PeriodMethod.A.AuxiliaryFunctionAnalyticBounds := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdeg hAux
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hEllLarge
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have hAuxBound := AuxiliaryFunctionEstimates.auxiliary_factor_growth_bound hInvPeriod h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.lambdaVar ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (xLeft Λ ℓ i) (seq2 Λ ℓ i t s) := fun i t s ht hs =>
    regularized_x_differentiable_in_strip Λ ℓ i _ (by have := coordinate_argument_im_le Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (auxiliary_composition_differentiable Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (auxiliary_composition_differentiable Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold auxiliaryFunction
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : seq2 Λ ℓ i (t + 1) s = seq2 Λ ℓ i t s + 1 := by simp only [seq2]; ring
    rw [e, pow_mul, pow_mul, sine_product_sq_add_one, regularized_x_add_one]
  · set E := Real.exp (71 * ℓ * A.lambdaVar ℓ ^ 2)
    have hOneLeE : 1 ≤ E := Real.one_le_exp (by unfold A.lambdaVar; positivity)
    have hb : ∀ i, ‖sineProduct Λ ℓ i (seq2 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖xLeft Λ ℓ i (seq2 Λ ℓ i t s)‖ ≤ E :=
      fun i => (hAuxBound i).2 _ (by have := coordinate_argument_im_le Λ ℓ hM hℓ i t s hs; linarith)
    unfold auxiliaryFunction
    refine (norm_sum_le _ _).trans ?_
    have hCoeffBound2 : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * (leftKer ℓ - m i)) * xLeft Λ ℓ i (seq2 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ Compat ℓ * E ^ (4 * leftKer ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ Compat ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast hAux m
      have hp : ∏ i, ‖sineProduct Λ ℓ i (seq2 Λ ℓ i t s) ^ (2 * (leftKer ℓ - m i)) *
          xLeft Λ ℓ i (seq2 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ leftKer ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ leftKer ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdeg i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖sineProduct Λ ℓ i (seq2 Λ ℓ i t s)‖ ^ 2) ^ (leftKer ℓ - m i) * ‖xLeft Λ ℓ i (seq2 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (leftKer ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ leftKer ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (leftKer ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ Compat ℓ * E ^ (4 * leftKer ℓ) := Finset.sum_le_sum hCoeffBound2
      _ = F.support.card * (2 ^ Compat ℓ * E ^ (4 * leftKer ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (leftKer ℓ ^ 4 : ℕ) * (2 ^ Compat ℓ * E ^ (4 * leftKer ℓ)) := by
          gcongr; exact_mod_cast card_support_le_pow_of_degreeOf_lt ℓ F hdeg
      _ ≤ hSqLeCube ℓ := by push_cast; rw [← mul_assoc]; exact auxiliary_monomial_sum_bound ℓ H.hEllLarge

end CyclicIsogenyBounds.PeriodMethod
