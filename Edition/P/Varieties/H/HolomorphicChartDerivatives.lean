/- Reading edition
Shows that derivatives of holomorphic maps are themselves holomorphic and agree with real
derivatives, decomposes the derivative of a composed directional derivative into a complex
linear part, and proves holomorphy of the Jacobian determinant.
-/

import Mathlib

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel.HolomorphicChartDerivatives
variable {n : ℕ} {σ W τ : (Fin n → ℂ) → Fin n → ℂ} {y z : Fin n → ℂ}

theorem fderiv_regular_of_contDiffAt (h : ContDiffAt ℂ ∞ σ z) : DifferentiableAt ℂ (fderiv ℂ σ) z ∧ ∀ᶠ y in 𝓝 z, fderiv ℝ σ y = (fderiv ℂ σ y).restrictScalars ℝ :=
  ⟨(h.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp), ((h.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono fun _ hy =>
    ((hy.differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ).fderiv⟩

theorem fderiv_transport_decomposition (h : ContDiffAt ℂ ∞ σ z) (hW : ContDiffAt ℝ ∞ W z) (hτ : ContDiffAt ℝ ∞ τ y) (e : τ y = z) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ σ (τ y) (W (τ y))) y ∧ ∃ T : (Fin n → ℂ) →L[ℝ] Fin n → ℂ, (∀ v, T (I • v) = I • T v) ∧
      fderiv ℝ (fun y => fderiv ℝ σ (τ y) (W (τ y))) y = ((1 : ℂ) • T + fderiv ℝ σ z ∘L fderiv ℝ W z) ∘L fderiv ℝ τ y := by
  subst e
  obtain ⟨d, e⟩ := fderiv_regular_of_contDiffAt h
  have g := ((ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) (Fin n → ℂ) ℝ ℝ).hasFDerivAt.comp _ (d.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have a := ((g.clm_apply (hW.differentiableAt (by simp)).hasFDerivAt).comp y (hτ.differentiableAt (by simp)).hasFDerivAt).fderiv
  refine ⟨(((h.restrict_scalars ℝ).fderiv_right (m := ∞) le_rfl).clm_apply hW).comp y hτ, _, fun v => ?_, a.trans (congrArg (· ∘L _) ((add_comm _ _).trans (congrArg (· + _) (one_smul ℂ _).symm)))⟩
  show fderiv ℂ (fderiv ℂ σ) (τ y) (I • v) (W (τ y)) = I • fderiv ℂ (fderiv ℂ σ) (τ y) v (W (τ y))
  rw [map_smul]
  rfl

theorem differentiableAt_jacobian_det (h : ContDiffAt ℂ ∞ σ z) : DifferentiableAt ℂ (fun y => (Matrix.of fun i j => fderiv ℝ σ y (Pi.single j 1) i).det) z := by
  obtain ⟨d, e⟩ := fderiv_regular_of_contDiffAt h
  have en : ∀ v i, DifferentiableAt ℂ (fun y => fderiv ℝ σ y v i) z := fun v i =>
    (differentiableAt_pi.1 (d.clm_apply (differentiableAt_const v)) i).congr_of_eventuallyEq (e.mono fun y h => congrArg (fun A : (Fin n → ℂ) →L[ℝ] Fin n → ℂ => A v i) h)
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact DifferentiableAt.fun_sum fun s _ => (HasFDerivAt.finsetProd fun i _ => (en _ _).hasFDerivAt).differentiableAt.const_mul _

end ProjectiveVarieties2.OperatorModel.HolomorphicChartDerivatives
