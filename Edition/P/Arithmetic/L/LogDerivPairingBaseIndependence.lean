/- Reading edition
Proves that pairing polynomials for different base coordinates agree after scaling by
powers of the base values, by checking evaluations using tangent closure under linear
combinations.
-/

import P.Arithmetic.L.LogDerivativePairingStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

namespace LogDerivPairingBaseIndependent

variable {F τ : Type} [Field F]

theorem eval_tangent_form_polynomial {Λ : Set τ} (s : LogTangentForms F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → F) :
    eval t (tangentFormPolynomial s z y b a) = s.value2 a b z (fun l => ∑ j, t j * y j l) := by
  classical
  unfold tangentFormPolynomial LogTangentForms.value2
  rw [← coe_aeval_eq_eval]
  change aeval t (aeval _ _) = _
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem is_tangent_vector_linear_combination {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, IsTangentVector ρ z (y j)) (t : Fin q → F) : IsTangentVector ρ z (fun l => ∑ j, t j * y j l) := by
  intro i
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, hy j i, mul_zero]

end LogDerivPairingBaseIndependent

open LogDerivPairingBaseIndependent in
theorem log_deriv_pairing_base_independent : LogDerivPairingBaseIndependent := by
  intro F ι τ _ _ _ Λ ρ s z q y hs hy b b' a
  have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  apply MvPolynomial.funext
  intro t
  simp only [map_mul, map_pow, eval_C, eval_tangent_form_polynomial]
  exact hs.glue _ (is_tangent_vector_linear_combination ρ z y hy t) a b b'

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
