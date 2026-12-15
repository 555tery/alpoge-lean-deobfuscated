/- Reading edition
Uses induction on total degree and derivations dual to the evaluation coordinates up to a
common factor to prove that lowest-degree coefficients vanish after specialization.
-/

module
public import P.Arithmetic.S.SplitPolynomialLiftExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial

namespace DerivativeVanishing

variable {S N : Type} [CommRing S] [DecidableEq N]

def mapCoeffs2 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)

omit [DecidableEq N] in
theorem coeff_mapCoeffs2 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mapCoeffs2 f P).coeff m = f (P.coeff m) := rfl

theorem derivation_eval_eq_eval_add_mul_pderiv (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mapCoeffs2 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mapCoeffs2 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [coeff_mapCoeffs2, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mapCoeffs2 D.toLinearMap.toAddMonoidHom (p + q) =
        mapCoeffs2 D.toLinearMap.toAddMonoidHom p + mapCoeffs2 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [coeff_mapCoeffs2]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mapCoeffs2 D.toLinearMap.toAddMonoidHom (p * X j) =
        mapCoeffs2 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [coeff_mapCoeffs2, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true, map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj, ite_false,
        map_zero]
      ring

theorem aeval_eq_of_vanish {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]

theorem specialization_of_minimal_index {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← aeval_eq_of_vanish φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, affine_height_le_projection_add_const => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have hSubSingleDegree : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := mapCoeffs2 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← derivation_eval_eq_eval_add_mul_pderiv (D k) z d k (hD k), hP, map_zero]
    have hLowCoeffZero : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := affine_height_le_projection_add_const α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        affine_height_le_projection_add_const _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, coeff_mapCoeffs2, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := specialization_of_minimal_index φ z d D hz hd hD n Q (β - Finsupp.single k 1) hSubSingleDegree hQz hLowCoeffZero
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := affine_height_le_projection_add_const _ (by omega)
    rw [hQ] at key
    simp [coeff_mapCoeffs2, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)

end DerivativeVanishing

theorem differential_specialization_bound : DerivativeVanishing := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP hBeta
  refine DerivativeVanishing.specialization_of_minimal_index φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (hBeta α (mem_support_iff.2 h)) (not_le.2 hα)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
