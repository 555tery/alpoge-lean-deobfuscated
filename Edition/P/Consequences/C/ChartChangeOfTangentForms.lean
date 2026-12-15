/- Reading edition
Rewrites the gluing form sums under a change of chart from index o to index b, expressing
them through rescaled coordinates z/z_b and rescaled tangent vectors.
-/

module
public import P.Consequences.C.CotangentGenerationHeightBounds
import P.AdditionalResults.H.HomogeneousPolynomialEvaluationScaling

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open MvPolynomial

theorem tangent_form_eval_change_chart {k F : Type} [Field k] [Field F] [Algebra k F] {r : ℕ} {Index3 : Type}
    {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {deg : Index3 → ℕ}
    (hRhoHeight : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : CotangentGenerators ρ) (z : Fin (r + 1) → F) (o b : Fin (r + 1)) (hzOne2 : z o = 1) (hzb : z b ≠ 0)
    (y : Fin (r + 1) → F) (hy : ArithmeticCore.Specialization16.IsTangentData ρ z y) (a : Fin ω.g) :
    ∑ l, aeval z (ω.c a o l) * y l =
      ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) := by
  have hq : (fun j => z j / z b) = fun j => (z b)⁻¹ * z j := funext fun j => div_eq_inv_mul _ _
  have hzAux : ArithmeticCore.Specialization16.IsTangentData ρ z z := by
    refine ⟨hy.1, fun i => ⟨(hy.2 i).1, ?_⟩⟩
    have h := congrArg (aeval z) (hRhoHeight i).sum_X_mul_pderiv
    simpa [map_sum, (hy.2 i).1] using h
  have hsep : ∑ l, aeval z (ω.c a b l) * z l = 0 :=
    (ω.mvPolynomial_of_separately_polynomial F z z hzAux).2 ⟨1, by simp⟩ a b
  have hGlue := ω.glue F z y hy a b o
  rw [hzOne2, one_pow, one_mul] at hGlue
  have hL : ∑ l, aeval z (ω.c a o l) * y l =
      (∑ l, aeval z (ω.c a b l) * y l) / z b ^ (ω.M + 1) := by
    rw [hGlue, mul_div_cancel_left₀ _ (pow_ne_zero _ hzb)]
  have hR : ∑ l, aeval (fun j => z j / z b) (ω.c a b l) * ((y l - z l / z b * y b) / z b) =
      ((z b)⁻¹ ^ ω.M / z b) * ∑ l, aeval z (ω.c a b l) * y l -
        ((z b)⁻¹ ^ ω.M / z b / z b * y b) * ∑ l, aeval z (ω.c a b l) * z l := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, hq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(ω.homogeneous a b l).aeval_const_mul]
    ring
  rw [hL, hR, hsep, mul_zero, sub_zero]
  field_simp
  rw [one_div, inv_pow, pow_succ]
  field_simp

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
