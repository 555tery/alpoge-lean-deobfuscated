/- Reading edition
Shows that evaluating the universal coefficient polynomial at the true coefficients
recovers ρᵢ(z), and that directional derivatives along directions with zero coefficient
part match derivatives of ρᵢ.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem universal_poly_eq_sum_rename (ρ : ι → MvPolynomial τ F) (i : ι) :
    universalRelation3 ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [universalRelation3, rename_monomial]

private theorem sum_elim_coefficient_vector_inl (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (supportCoeffs ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem aeval_universal_relation (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (supportCoeffs ρ) z) (universalRelation3 ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [universal_poly_eq_sum_rename, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    sum_elim_coefficient_vector_inl, eval_monomial]

private theorem aeval_pderiv_inr_universal_poly (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (supportCoeffs ρ) z) (pderiv (Sum.inr t) (universalRelation3 ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [universal_poly_eq_sum_rename, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, sum_elim_coefficient_vector_inl, eval_monomial]
  push_cast
  ring

theorem universal_poly_eval_deriv : UniversalPolyEvalDeriv := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨aeval_universal_relation ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [aeval_pderiv_inr_universal_poly]

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
