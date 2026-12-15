/- Reading edition
Studies derivatives of conjugations A⁻¹JA by a varying unit, computing the derivative via
a commutator and proving a uniform first-order remainder estimate near a point of a
product space.
-/

import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel.ConjugationDerivativeEstimates

variable {Y B : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem tendsto_prod_const_snd (y₀ : Y) (s : B) : Tendsto (fun q : Y × B => (q.1, s)) (𝓝 y₀ ×ˢ 𝓝 s) (𝓝 (y₀, s)) := by
  rw [← nhds_prod_eq]
  exact Continuous.tendsto' (by fun_prop) _ _ rfl

theorem eventually_norm_taylor_remainder_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Y × B → F} {y₀ : Y} {s : B}
    (hf : ContDiffAt ℝ 1 f (y₀, s)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s,
      ‖f q - f (q.1, s) - fderiv ℝ f (q.1, s) (0, q.2 - s)‖ ≤ ε * ‖q.2 - s‖ := by
  have h1 : HasStrictFDerivAt f (fderiv ℝ f (y₀, s)) (y₀, s) := hf.hasStrictFDerivAt (by simp)
  have h2 : ContinuousAt (fderiv ℝ f) (y₀, s) := hf.continuousAt_fderiv (by simp)
  have ht : Tendsto (fun q : Y × B => (q, (q.1, s))) (𝓝 y₀ ×ˢ 𝓝 s) (𝓝 ((y₀, s), (y₀, s))) := by
    rw [← nhds_prod_eq]
    exact Continuous.tendsto' (by fun_prop) _ _ rfl
  have h3 := ht.eventually (h1.isLittleO.def (half_pos hε))
  have h4 := (h2.tendsto.comp (tendsto_prod_const_snd y₀ s)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [h3, h4] with q hq hq'
  have e1 : q - (q.1, s) = (0, q.2 - s) := by ext <;> simp
  have e2 : ‖((0 : Y), q.2 - s)‖ = ‖q.2 - s‖ := by simp [Prod.norm_def]
  have h5 : ‖f q - f (q.1, s) - fderiv ℝ f (y₀, s) (0, q.2 - s)‖ ≤ ε / 2 * ‖q.2 - s‖ := by
    simpa only [e1, e2] using hq
  have h6 : ‖fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)‖ ≤ ε / 2 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact le_of_lt hq'
  have h7 : ‖(fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)) (0, q.2 - s)‖ ≤ ε / 2 * ‖q.2 - s‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
  have e3 : f q - f (q.1, s) - fderiv ℝ f (q.1, s) (0, q.2 - s) =
      (f q - f (q.1, s) - fderiv ℝ f (y₀, s) (0, q.2 - s)) +
        (fderiv ℝ f (y₀, s) - fderiv ℝ f (q.1, s)) (0, q.2 - s) := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  linarith

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem ring_inverse_eq_of_mul_eq_one {A P : R} (hu : IsUnit A) (h : P * A = 1) : Ring.inverse A = P := by
  calc Ring.inverse A = P * A * Ring.inverse A := by rw [h, one_mul]
    _ = P := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

theorem fderiv_conjugate_by_inverse {A : Y → R} {p : Y} (hA : DifferentiableAt ℝ A p) (hu : IsUnit (A p)) (J : R) (w : Y) {P X : R}
    (hP : P * A p = 1) (hX : X * A p = fderiv ℝ A p w) :
    fderiv ℝ (fun q => Ring.inverse (A q) * J * A q) p w = P * (J * X - X * J) * A p := by
  have hPe := ring_inverse_eq_of_mul_eq_one hu hP
  have hr : A p * P = 1 := by rw [← hPe, Ring.mul_inverse_cancel _ hu]
  obtain ⟨a, ha⟩ := hu
  have hi : ((a⁻¹ : Rˣ) : R) = P := by rw [← hPe, ← ha, Ring.inverse_unit]
  have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) a
  rw [ha, hi] at h0
  have h1 := h0.comp p hA.hasFDerivAt
  have h2 := (h1.mul_const' J).mul' hA.hasFDerivAt
  have h3 : fderiv ℝ (fun q => Ring.inverse (A q) * J * A q) p = _ := h2.fderiv
  rw [h3]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply, Function.comp_apply, smul_eq_mul,
    op_smul_eq_mul, hPe, ← hX]
  have e : P * (X * A p) * P = P * X := by rw [mul_assoc, mul_assoc, hr, mul_one]
  rw [e]
  noncomm_ring

theorem eventually_conj_inv_taylor_bound {A : Y × B → R} {D : Set (Y × B)} (hD : IsOpen D) (hA : ContDiffOn ℝ ∞ A D)
    (hu : ∀ q ∈ D, IsUnit (A q)) (J : R) {y₀ : Y} {s : B} (h0 : (y₀, s) ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, q ∈ D ∧ (q.1, s) ∈ D ∧ ∀ P P' X : R, P * A q = 1 → P' * A (q.1, s) = 1 →
      X * A (q.1, s) = fderiv ℝ A (q.1, s) (0, q.2 - s) →
        ‖P * J * A q - P' * J * A (q.1, s) - P' * (J * X - X * J) * A (q.1, s)‖ ≤ ε * ‖q.2 - s‖ := by
  have hA1 : ContDiffAt ℝ 1 A (y₀, s) := (hA.contDiffAt (hD.mem_nhds h0)).of_le (by exact_mod_cast le_top)
  have hi : ContDiffAt ℝ 1 (fun q => Ring.inverse (A q)) (y₀, s) := by
    obtain ⟨a, ha⟩ := hu _ h0
    have h1 : ContDiffAt ℝ 1 (Ring.inverse : R → R) (A (y₀, s)) := ha ▸ contDiffAt_ringInverse ℝ a
    exact h1.comp (y₀, s) hA1
  have hF : ContDiffAt ℝ 1 (fun q => Ring.inverse (A q) * J * A q) (y₀, s) := (hi.mul contDiffAt_const).mul hA1
  have h1 : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, q ∈ D := by
    rw [← nhds_prod_eq]
    exact hD.mem_nhds h0
  have h2 : ∀ᶠ q in 𝓝 y₀ ×ˢ 𝓝 s, (q.1, s) ∈ D := (tendsto_prod_const_snd y₀ s).eventually (hD.mem_nhds h0)
  filter_upwards [h1, h2, eventually_norm_taylor_remainder_le hF hε] with q hq hq' hb
  refine ⟨hq, hq', fun P P' X hP hP' hX => ?_⟩
  have hd : DifferentiableAt ℝ A (q.1, s) := (hA.contDiffAt (hD.mem_nhds hq')).differentiableAt (by simp)
  rw [fderiv_conjugate_by_inverse hd (hu _ hq') J _ hP' hX, ring_inverse_eq_of_mul_eq_one (hu _ hq) hP, ring_inverse_eq_of_mul_eq_one (hu _ hq') hP'] at hb
  exact hb

end ProjectiveVarieties2.OperatorModel.ConjugationDerivativeEstimates
