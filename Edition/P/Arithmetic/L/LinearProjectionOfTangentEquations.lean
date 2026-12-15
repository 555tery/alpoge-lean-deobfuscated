/- Reading edition
Shows that linear projection to the base field commutes with scaled embedding expressions
and preserves the associated tangent equations.
-/

import P.Arithmetic.T.TraceCoordinateDescentBounds
import P.Vojta.S.ScaledEmbeddingDifferentialLinearAlgebra

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

namespace LinearProjectionCompatibility

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem linear_map_log_deriv_direction (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.logDeriv4 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.logDeriv4 c t ϑ (π ∘ w) l := by
  rw [ScaledEmbeddingDifferentials.log_deriv_eq_sum_single2, ScaledEmbeddingDifferentials.log_deriv_eq_sum_single2 (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, ScaledEmbeddingDifferentials.log_deriv_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem tangent_equations_of_projection (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.isScaledTangentDirection ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.isScaledTangentDirection ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coord2 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.coord2 c t ϑ l) :=
    funext fun l => ScaledEmbeddingDifferentials.coord_map 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.coord2 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.coord2 c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.logDeriv4 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.logDeriv4 c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [linear_map_log_deriv_direction, hw]
  rw [hA, ScaledEmbeddingDifferentials.coord_map, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end LinearProjectionCompatibility

theorem linear_projection_compatibility : LinearProjectionCompatibility := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => LinearProjectionCompatibility.linear_map_log_deriv_direction 𝒮 π c t ϑ w l, fun w h =>
      LinearProjectionCompatibility.tangent_equations_of_projection 𝒮 π ρ w h⟩

end ArithmeticCore.ExtendedVars.PointBounds2.LinearPeriodBounds
