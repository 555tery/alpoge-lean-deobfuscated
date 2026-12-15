/- Reading edition
For a homogeneous ternary polynomial G of positive degree satisfying a smoothness
condition, shows each sheared derivative polynomial is homogeneous and that the family has
no common nonzero zero over the algebraic closure, using Euler's identity.
-/

import P.Arithmetic.P.PlaneCurveShearStatements

noncomputable section

namespace ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex

open MvPolynomial

namespace ShearFamilyNoCommonZero

theorem shear_value_is_homogeneous {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) (p : Fin 3 × Fin 3) : (shearFamily Λ G p).IsHomogeneous (N - 1 + Λ.card) := by
  unfold shearFamily
  by_cases hc : p.1 ∈ Λ
  · have hk : (Λ.erase p.1).card = Λ.card - 1 := Finset.card_erase_of_mem hc
    have h1 : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨_, hc⟩
    have e : N - 1 + Λ.card = N - 1 + 1 + (Λ.erase p.1).card := by omega
    rw [ite_eq_left hc, e]
    exact ((hG.pderiv (i := p.1)).mul (isHomogeneous_X F p.1)).mul (isHomogeneous_X_pow p.2 _)
  · rw [ite_eq_right hc, Finset.erase_eq_of_notMem hc, mul_one]
    exact (hG.pderiv (i := p.1)).mul (isHomogeneous_X_pow p.2 _)

theorem pderiv_mul_eq_zero_of_shear_vanish {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {t : Fin 3 → AlgebraicClosure F} (ht : ∀ p, aeval t (shearFamily Λ G p) = 0) {j : Fin 3} (hj : t j ≠ 0)
    (c : Fin 3) : aeval t (pderiv c G) * (if c ∈ Λ then t c else 1) = 0 := by
  have h := ht (c, j)
  simp only [shearFamily, map_mul, map_pow, aeval_X] at h
  have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hj)
  split_ifs at h' ⊢ <;> simpa using h'

theorem sum_mul_aeval_pderiv_eq_degree_mul_aeval {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hG : G.IsHomogeneous N)
    (t : Fin 3 → AlgebraicClosure F) : ∑ c, t c * aeval t (pderiv c G) = N * aeval t G := by
  have h := congrArg (aeval t) hG.sum_X_mul_pderiv
  simpa [map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] using h

end ShearFamilyNoCommonZero

open ShearFamilyNoCommonZero in
theorem shear_family_no_common_zero : ShearFamilyNoCommonZero := by
  intro N F _ _ Λ G hN hG hS
  refine ⟨shear_value_is_homogeneous hG, fun t ht => ?_⟩
  by_contra hPos12
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hPos12
  have hj' : t j ≠ 0 := hj
  have hWitness := pderiv_mul_eq_zero_of_shear_vanish ht hj'
  have hsum : ∑ c, t c * aeval t (pderiv c G) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h := hWitness c
    by_cases hc : c ∈ Λ
    · rw [ite_eq_left hc] at h
      rw [mul_comm]
      exact h
    · rw [ite_eq_right hc, mul_one] at h
      rw [h, mul_zero]
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have hGNonneg : aeval t G = 0 := by
    rw [sum_mul_aeval_pderiv_eq_degree_mul_aeval hG t] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨c, hc0, hCardLe18⟩ := hS t hPos12 hGNonneg
  have h := hWitness c
  by_cases hc : c ∈ Λ
  · rw [ite_eq_left hc] at h
    exact (mul_ne_zero hc0 (hCardLe18 hc)) h
  · rw [ite_eq_right hc, mul_one] at h
    exact hc0 h

end ArithmeticCore.WeightedCopyFamily.ProjectiveLineIndex
