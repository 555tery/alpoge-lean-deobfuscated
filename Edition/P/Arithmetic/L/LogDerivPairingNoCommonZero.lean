/- Reading edition
Proves that when z and tangent directions are independent and z_b is nonzero, the pairing
polynomials have no common nonzero zero over the algebraic closure, using admissibility of
the structure.
-/

import P.Arithmetic.L.LogDerivPairingBaseIndependence

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound

open MvPolynomial

namespace LogDerivPairingNoCommonZero

variable {F τ : Type} [Field F] {L : Type} [Field L] [Algebra F L]

theorem aeval_log_deriv_pairing {Λ : Set τ} (s : LogTangentForms F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → L) :
    aeval t (tangentFormPolynomial s z y b a) = s.value2 a b (algebraMap F L ∘ z) (fun l => ∑ j, t j * algebraMap F L (y j l)) := by
  classical
  unfold tangentFormPolynomial LogTangentForms.value2
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem is_tangent_vector_linear_combination {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, IsTangentVector ρ z (y j)) (t : Fin q → L) :
    IsTangentVector ρ (algebraMap F L ∘ z) (fun l => ∑ j, t j * algebraMap F L (y j l)) := by
  intro i
  have h : ∀ j, ∑ l, algebraMap F L (y j l) * aeval (algebraMap F L ∘ z) (pderiv l (ρ i)) = 0 := by
    intro j
    have e := congrArg (algebraMap F L) (hy j i)
    rw [map_sum, map_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aeval_algebraMap_apply]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, h j, mul_zero]

end LogDerivPairingNoCommonZero

open LogDerivPairingNoCommonZero in
theorem log_deriv_pairing_no_common_zero : LogDerivPairingNoCommonZero := by
  intro F ι τ _ _ _ Λ ρ s z q y b hs hy hind hb t ht
  have hb' : algebraMap F (AlgebraicClosure F) (z b) ≠ 0 := (map_ne_zero _).mpr hb
  have hZeroTerm : ∀ a c, aeval t (tangentFormPolynomial s z y c a) = 0 := by
    intro a c
    have hg := congrArg (aeval t) (log_deriv_pairing_base_independent F ι τ Λ ρ s z q y hs hy b c a)
    rw [map_mul, map_mul, ht a, mul_zero, eq_comm, mul_eq_zero, map_pow, aeval_C] at hg
    exact hg.resolve_left (pow_ne_zero _ hb')
  obtain ⟨u, hu⟩ := hs.free _ (is_tangent_vector_linear_combination ρ z y hy t) fun a c => by rw [← aeval_log_deriv_pairing]; exact hZeroTerm a c
  funext j
  refine (Module.forall_dual_apply_eq_zero_iff F (t j)).mp fun f => ?_
  have e : ∀ (w : AlgebraicClosure F) (c : F), f (w * algebraMap F _ c) = f w * c := fun w c => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key := Fintype.linearIndependent_iff.mp hind (Fin.cons (-f u) fun j => f (t j)) (by
    funext l
    have hl := congrArg f (congrFun hu l)
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, e] at hl
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul,
      Pi.zero_apply]
    linear_combination hl) j.succ
  simpa using key

end ArithmeticCore.WeightedCopyFamily.tangentFormMinorLowerBound
