/- Reading edition
Extends derivations and algebra maps to complex base changes, computes them on pure
tensors, and records finite generation and analyticity facts for one-variable functions.
-/

import Mathlib

set_option autoImplicit false

open TensorProduct

namespace ProjectiveVarieties2.TensorModel

noncomputable def quarterMin {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (δ : Derivation k A A) :
    Derivation ℂ (ℂ ⊗[k] A) (ℂ ⊗[k] A) :=
  Derivation.mk' ((δ.toLinearMap : A →ₗ[k] A).baseChange ℂ) (by
    intro a b
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul c x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul c' y =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add, mul_comm c' c]
      | add y z hy hz => simp only [mul_add, map_add, hy, hz, smul_add, add_smul]; abel
    | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', smul_add, add_smul]; abel)

theorem base_change_derivation_tmul {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (δ : Derivation k A A) (c : ℂ) (x : A) :
    quarterMin δ (c ⊗ₜ x) = c ⊗ₜ δ x := rfl

noncomputable def point2 {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (φ : A →ₐ[k] ℂ) :
    ℂ ⊗[k] A →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ ℂ) φ fun _ _ => Commute.all _ _

theorem point_to_model_tmul {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (φ : A →ₐ[k] ℂ) (c : ℂ) (x : A) :
    point2 φ (c ⊗ₜ x) = c * φ x := by
  simp [point2, Algebra.TensorProduct.lift_tmul]

theorem eval_sum_smul_baseChange_derivation {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {p : ℕ}
    (δ : Fin p → Derivation k A A) (v : Fin p → ℂ) (φ : A →ₐ[k] ℂ) (x : A) :
    point2 φ ((∑ i, v i • quarterMin (δ i)) (1 ⊗ₜ x)) = ∑ i, v i * φ (δ i x) := by
  simp [map_sum, base_change_derivation_tmul, point_to_model_tmul]

theorem exists_finset_adjoin_tensor_eq_top (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ t : Finset (ℂ ⊗[k] A), Algebra.adjoin ℂ (t : Set (ℂ ⊗[k] A)) = ⊤ :=
  (inferInstance : Algebra.FiniteType ℂ (ℂ ⊗[k] A)).out

theorem analyticOnNhd_and_fderiv_of_hasDerivAt {g g' : ℂ → ℂ} {r : ℝ} (hg : ∀ s ∈ Metric.ball (0 : ℂ) r, HasDerivAt g (g' s) s) (hr : 0 < r) :
    AnalyticOnNhd ℂ (fun y : Fin 1 → ℂ => g (y 0)) (Metric.ball 0 r) ∧
      fderiv ℂ (fun y : Fin 1 → ℂ => g (y 0)) 0 (fun _ => 1) = g' 0 := by
  have hd : DifferentiableOn ℂ g (Metric.ball 0 r) := fun s hs =>
    (hg s hs).differentiableAt.differentiableWithinAt
  have ha : AnalyticOnNhd ℂ g (Metric.ball 0 r) := hd.analyticOnNhd Metric.isOpen_ball
  let P : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  constructor
  · refine ha.comp (f := fun y : Fin 1 → ℂ => P y) (fun y _ => P.analyticAt y) ?_
    intro y hy
    simp only [Metric.mem_ball, dist_zero_right] at hy ⊢
    exact lt_of_le_of_lt (norm_le_pi_norm y 0) hy
  · have h := (hg 0 (Metric.mem_ball_self hr)).comp_hasFDerivAt_of_eq (0 : Fin 1 → ℂ) P.hasFDerivAt rfl
    rw [show (fun y : Fin 1 → ℂ => g (y 0)) = g ∘ fun y => P y from rfl, h.fderiv]
    simp [P]

end ProjectiveVarieties2.TensorModel
