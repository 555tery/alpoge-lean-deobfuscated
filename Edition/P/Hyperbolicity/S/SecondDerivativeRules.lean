/- Reading edition
Provides second Fréchet derivative rules for affine compositions, sums, differences,
scaled squared norms, and nonpositivity of the Hessian at local maxima of C² functions.
-/

import Mathlib

noncomputable section

open Filter Topology

namespace ArithmeticCore.Hyperbolic2.MollifiedLowerBoundStep.Lattice4


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hessian_comp_affine {χ : F → ℝ} (a : F) (K : E →L[ℝ] F) {x : E}
    (hχ : ContDiffAt ℝ 2 χ (a + K x)) (u v : E) :
    fderiv ℝ (fderiv ℝ fun x => χ (a + K x)) x u v = fderiv ℝ (fderiv ℝ χ) (a + K x) (K u) (K v) := by
  have hA : ∀ y, HasFDerivAt (fun x => a + K x) K y := fun y => K.hasFDerivAt.const_add a
  have heq : fderiv ℝ (fun x => χ (a + K x)) =ᶠ[𝓝 x] fun y => (fderiv ℝ χ (a + K y)).comp K := by
    filter_upwards [(hA x).continuousAt.eventually (hχ.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y (hA y)).fderiv
  have h2 : DifferentiableAt ℝ (fderiv ℝ χ) (a + K x) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h3 : HasFDerivAt (fun y => (fderiv ℝ χ (a + K y)).comp K) _ x :=
    (h2.hasFDerivAt.comp x (hA x)).clm_comp (hasFDerivAt_const K x)
  rw [heq.fderiv_eq, h3.fderiv]
  simp

theorem hessian_add {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (u v : E) : fderiv ℝ (fderiv ℝ fun x => f x + g x) x u v =
      fderiv ℝ (fderiv ℝ f) x u v + fderiv ℝ (fderiv ℝ g) x u v := by
  have heq : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 x] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_add (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h3 : HasFDerivAt (fun y => fderiv ℝ f y + fderiv ℝ g y) _ x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.add
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [heq.fderiv_eq, h3.fderiv]
  rfl

theorem fderiv_fderiv_sub2 {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (u v : E) : fderiv ℝ (fderiv ℝ fun x => f x - g x) x u v =
      fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ (fderiv ℝ g) x u v := by
  have heq : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 x] fun y => fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_sub (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h3 : HasFDerivAt (fun y => fderiv ℝ f y - fderiv ℝ g y) _ x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  rw [heq.fderiv_eq, h3.fderiv]
  rfl

theorem hessian_const_mul_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : ℝ)
    (x v : H) : fderiv ℝ (fderiv ℝ fun x => a * ‖x‖ ^ 2) x v v = 2 * a * ‖v‖ ^ 2 := by
  have : fderiv ℝ (fun x : H => a * ‖x‖ ^ 2) = fun y => ((2 * a) • innerSL ℝ (E := H)) y := by
    ext y w
    rw [fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero y), fderiv_norm_sq]
    simp; ring
  rw [this, ContinuousLinearMap.fderiv, smul_apply, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]

theorem fderiv_fderiv_nonpos_of_isLocalMax {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (h : IsLocalMax f x) (v : E) : fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  set K : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  set φ : ℝ → ℝ := fun t => f (x + K t)
  have hK0 : x + K 0 = x := by simp [K]
  have hfNeZero2 : ContDiffAt ℝ 2 f (x + K 0) := by rw [hK0]; exact hf
  have hφ : ContDiffAt ℝ 2 φ 0 := hfNeZero2.comp (0 : ℝ) (contDiffAt_const.add K.contDiff.contDiffAt)
  have hmax : IsLocalMax φ 0 := by
    have h' : IsLocalMax f (x + K 0) := by rw [hK0]; exact h
    exact h'.comp_continuous (g := fun t : ℝ => x + K t) (by fun_prop)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e1 : deriv (deriv φ) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
    show fderiv ℝ (fun t => fderiv ℝ φ t 1) 0 1 = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp only [add_apply, ContinuousLinearMap.flip_apply]
    rw [hessian_comp_affine x K hfNeZero2 1 1, hK0]
    simp [K]
  by_contra hpos
  push Not at hpos
  have hMin2 := isLocalMin_of_deriv_deriv_pos (by rwa [e1]) hmax.deriv_eq_zero hφ.continuousAt
  have hconst : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmax, hMin2] with t h1 h2
    exact le_antisymm h1 h2
  have hDerivative : deriv φ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq]
    simp
  have := hDerivative.deriv_eq
  rw [e1] at this
  simp at this
  linarith



end ArithmeticCore.Hyperbolic2.MollifiedLowerBoundStep.Lattice4
