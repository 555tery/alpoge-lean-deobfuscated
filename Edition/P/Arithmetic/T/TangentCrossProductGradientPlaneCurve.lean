/- Reading edition
Shows that for a smooth projective plane curve point z and an independent tangent
direction y, the cross product z × y is a nonzero multiple of the gradient of G at z.
-/

import P.Arithmetic.P.PlaneCurveShearStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open MvPolynomial

namespace TangentCrossProductGradient

theorem cross_product_eq_smul_of_orthogonal {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (hzSpec3 : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have hIdem : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, hzSpec3, zero_smul, zero_smul, sub_zero]
  have hOneLe : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact hIdem
  rw [LinearIndependent.pair_iff' hg] at hOneLe
  push Not at hOneLe
  obtain ⟨c, hc⟩ := hOneLe
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem gradient_ne_zero_of_log_smooth {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : logSmoothPlaneCurve Λ G) (hz : z ≠ 0) (hContainsBounded2 : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hContainsBounded2
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem gradient_dot_point_eq_zero {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (hContainsBounded2 : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hContainsBounded2, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem gradient_dot_tangent_eq_zero2 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : IsTangentVector (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end TangentCrossProductGradient

theorem tangent_cross_product_gradient : TangentCrossProductGradient := by
  intro N F _ Λ G z y hG hsmooth hContainsBounded2 hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact TangentCrossProductGradient.cross_product_eq_smul_of_orthogonal (TangentCrossProductGradient.gradient_ne_zero_of_log_smooth hsmooth hz hContainsBounded2)
    (TangentCrossProductGradient.gradient_dot_point_eq_zero hG hContainsBounded2) (TangentCrossProductGradient.gradient_dot_tangent_eq_zero2 hy) hzy

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
