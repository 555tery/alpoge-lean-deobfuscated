/- Reading edition
Shows that replacing tangent directions by an affine combination ∑ G y + c z transforms
the pairing polynomials and log forms by substitution with the transposed matrix, by
comparing evaluations over an infinite field.
-/

import P.Arithmetic.L.LogDerivativePairingStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial AmpleCotangent2.TangentHeightLowerBound

private theorem eval_aeval10 {F : Type} [CommRing F] {κ : Type} {q : ℕ} (t : Fin q → F)
    (f : κ → MvPolynomial (Fin q) F) (p : MvPolynomial κ F) :
    eval t (aeval f p) = aeval (fun v => eval t (f v)) p := by
  induction p using MvPolynomial.induction_on <;> simp_all

private theorem eval_matrix_subst {F : Type} [CommRing F] {q : ℕ} (t : Fin q → F) (G : Matrix (Fin q) (Fin q) F)
    (p : MvPolynomial (Fin q) F) : eval t (subst G p) = eval (fun i => ∑ j, G i j * t j) p := by
  rw [subst, eval_aeval10, ← coe_aeval_eq_eval]
  exact congrArg (fun f => aeval f p) (funext fun i => by simp)

open Classical in
private theorem eval_log_deriv_pairing {F τ : Type} [Field F] {Λ : Set τ} (s : LogTangentForms F Λ) (z : τ → F) {q : ℕ}
    (w : Fin q → τ → F) (b : τ) (a : Fin s.N) (t : Fin q → F) :
    eval t (tangentFormPolynomial s z w b a) = s.value2 a b z fun l => ∑ j, w j l * t j := by
  rw [tangentFormPolynomial, eval_aeval10, LogTangentForms.value2]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun v => ?_)
  rcases v with l | l
  · simp
  · by_cases hl : l ∈ Λ <;> simp [hl, div_eq_inv_mul, mul_comm]

private theorem eval_log_forms {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (w : Fin q → κ → F)
    (p : κ × κ) (t : Fin q → F) :
    eval t (tangentWedgeForm z w p) = z p.1 * ∑ j, w j p.2 * t j - z p.2 * ∑ j, w j p.1 * t j := by
  simp [tangentWedgeForm]

private theorem is_tangent_vector_sum_mul {F ι τ : Type} [Field F] [Fintype τ] {ρ : ι → MvPolynomial τ F} {z : τ → F} {q : ℕ}
    {y : Fin q → τ → F} (hy : ∀ j, IsTangentVector ρ z (y j)) (w : Fin q → F) :
    IsTangentVector ρ z fun l => ∑ k, y k l * w k := by
  intro i
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  calc ∑ l, y k l * w k * aeval z (pderiv l (ρ i)) = w k * ∑ l, y k l * aeval z (pderiv l (ρ i)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [hy k i, mul_zero]

private theorem sum_basis_change_rearrange {F : Type} [CommRing F] {κ : Type} {q : ℕ} (z : κ → F) (y : Fin q → κ → F)
    (G : Matrix (Fin q) (Fin q) F) (c t : Fin q → F) (l : κ) :
    ∑ j, (∑ k, G j k • y k + c j • z) l * t j =
      ∑ k, y k l * ∑ j, G.transpose k j * t j + (∑ j, c j * t j) * z l := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun j k => G j k * y k l * t j)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem log_deriv_pairing_linear_change : LogDerivPairingLinearChange := by
  intro F ι τ _ _ _ Λ ρ s z q y G c b hs hy
  have : Infinite F := CharZero.infinite F
  refine ⟨fun a => MvPolynomial.funext fun t => ?_, fun p => MvPolynomial.funext fun t => ?_⟩
  · rw [eval_matrix_subst, eval_log_deriv_pairing, eval_log_deriv_pairing]
    have hFun : (fun l => ∑ j, (∑ k, G j k • y k + c j • z) l * t j) =
        (fun l => ∑ k, y k l * ∑ j, G.transpose k j * t j) + (∑ j, c j * t j) • z := by
      funext l
      rw [sum_basis_change_rearrange]
      simp
    rw [hFun]
    exact hs.pairCondition _ (is_tangent_vector_sum_mul hy _) a b _
  · rw [eval_matrix_subst, eval_log_forms, eval_log_forms, sum_basis_change_rearrange, sum_basis_change_rearrange]
    ring

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
