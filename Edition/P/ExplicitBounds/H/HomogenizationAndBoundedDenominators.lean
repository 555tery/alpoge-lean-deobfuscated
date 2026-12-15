/- Reading edition
Bounds homogenization, differentiation and substitution of integer polynomials and uses a
bounded inverse hypothesis to eliminate an algebraic root from denominators.
-/

import P.ExplicitBounds.R.RelativeHeightSpecializationStatements
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels
open Fintype (card)

namespace BezoutDenominator2

theorem eval_pair_eq_aeval2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem eval_option_equiv_left3 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalAtRoot c x Θ (optionEquivLeft ℤ _ R) = aeval
        (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalAtRoot, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C,
        algebraMap_int_eq]
    simp [evalParamsAndVars]
  | add p q hp hq => simp [evalAtRoot, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalAtRoot, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, eval_pair_eq_aeval2]

theorem aeval_mul_of_homogeneous {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
    (hP : P.IsHomogeneous k) (d : S) (y : σ → S) : aeval (fun i => d * y i) P =
        d ^ k * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk : ∑ i ∈ m.support, m i = k := by
    have := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hk]
  ring

def homogenizeToDegree6 {σ : Type} (Q : MvPolynomial σ ℤ) (n : ℕ) : MvPolynomial (Option σ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), X none ^ (n - k) * rename some (homogeneousComponent k Q)

theorem aeval_homogenize_scaled {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
    (hQ : Q.totalDegree ≤ n)
    (d : S) (y : σ → S) :
    aeval (fun o => o.elim d fun i => d * y i) (homogenizeToDegree6 Q n) = d ^ n * aeval y Q := by
  have hsum : ∑ k ∈ Finset.range (n + 1), homogeneousComponent k Q = Q := by
    conv_rhs => rw [← sum_homogeneousComponent Q]
    refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_).symm
    rw [Finset.mem_range, not_lt] at hk
    exact homogeneousComponent_eq_zero k Q (by omega)
  conv_rhs => rw [← hsum]
  rw [homogenizeToDegree6, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename]
  have : ((fun o : Option σ => o.elim d fun i => d * y i) ∘ some) = fun i => d * y i := rfl
  rw [this, aeval_mul_of_homogeneous (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem bounded_homogeneous_component {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q)
    (k : ℕ) :
    Bounded2 g (homogeneousComponent k Q) := by
  have hsub : (homogeneousComponent k Q).support ⊆ Q.support := fun m hm => by
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    split_ifs at hm with h
    · exact mem_support_iff.2 hm
    · exact absurd rfl hm
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hQ.1, le_trans ?_ hQ.2⟩
  calc ∑ a ∈ (homogeneousComponent k Q).support, ((homogeneousComponent k Q).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent k Q).support, (Q.coeff a).natAbs := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [coeff_homogeneousComponent]
        split_ifs <;> simp
    _ ≤ ∑ a ∈ Q.support, (Q.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem bounded_homogenize_to_degree {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q) :
    Bounded2 (3 * g + 1) (homogenizeToDegree6 Q g) := by
  have h := DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_sum (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega)
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable none) (g - k))
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
              (bounded_homogeneous_component hQ k) some))
  rw [Finset.card_range] at h
  exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) h

theorem eval_eq_zero_of_algebraic_independent {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalParamsAndVars (algebraMap F K ∘ c) t f = 0) : evalParamsAndVars c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      evalParamsAndVars a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (evalParamsAndVars a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [evalParamsAndVars, ψ]
      · cases i <;> simp [evalParamsAndVars, ψ]
    exact congrArg (fun φ : MvPolynomial (γ ⊕ ι) ℤ →+* R => φ p) this
  have hMapEvalCZero : MvPolynomial.map (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] F).toRingHom (ψ f) = 0 := by
    refine (injective_iff_map_eq_zero _).1 ht _ ?_
    rw [key] at hf
    rw [aeval_def, eval₂_map]
    convert hf using 2
    ext p <;> simp
  have hMapEvalCPrimeZero : MvPolynomial.map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom (ψ f) = 0 := by
    ext m
    have h0 := congrArg (fun p => p.coeff m) hMapEvalCZero
    simp only [coeff_map, AddMonoidAlgebra.coeff_zero] at h0 ⊢
    exact hc _ (RingHom.mem_ker.2 h0)
  rw [key]
  have := congrArg (eval₂ (RingHom.id S) T) hMapEvalCPrimeZero
  rw [eval₂_map, RingHom.id_comp, eval₂_zero] at this
  exact this

theorem aeval_option_equiv_left_symm {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) =
        evalAtRoot c x Θ p := by
  rw [← eval_option_equiv_left3, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        evalParamsAndVars c x p := by
  rw [aeval_rename, eval_pair_eq_aeval2]
  rfl

theorem bounded_option_equiv_left_symm2 {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : UnivariateCoefficientBound N p) :
    Bounded2 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_of_univariate_coeff_bound
      (by rwa [AlgEquiv.apply_symm_apply])

theorem univariate_coefficient_bound_derivative {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : UnivariateCoefficientBound g W) :
    UnivariateCoefficientBound (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (hW.2 (k + 1))
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem eval_derivative_ne_zero_of_minimal {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hMonic14 : W.Monic) (hW : evalAtRoot c x ϑ W = 0)
    (hBelowFind : ArithBounds.FrameSpecialization.IsMinimalAtRoot c x ϑ W) : evalAtRoot c x ϑ (Polynomial.derivative W) ≠
        0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [hMonic14.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalAtRoot] at hW
  have := hBelowFind _ (Polynomial.degree_derivative_lt hMonic14.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      hMonic14.coeff_natDegree] at this
  simp [evalParamsAndVars] at this
  exact_mod_cast this

theorem thousand_mul_succ_sq_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ baseGrowth a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem exists_bounded_quotient_of_inverse_bound {G : ℕ → ℕ} (inverse : BoundedInverseAtRoot G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hMonic14 : W.Monic)
    (hW : UnivariateCoefficientBound N W)
    (hWZero3 : evalAtRoot c t ϑ W = 0) (hBelowFind : ArithBounds.FrameSpecialization.IsMinimalAtRoot c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded2 N b₁) (h₂ : Bounded2 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 (G N) D ∧
      Bounded2 (2 * G N + 1 + N) P ∧ evalParamsAndVars c t D ≠ 0 ∧
      evalParamsAndVars c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hInverseRelation, hInverseBound⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) hMonic14 hW
    (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded h₂) hWZero3 hBelowFind
        (by rwa [eval_option_equiv_left3])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
          (bounded_option_equiv_left_symm2 hb') h₁, hInverseRelation, ?_⟩
  rw [map_mul, aeval_option_equiv_left_symm, hInverseBound, eval_option_equiv_left3, mul_assoc, hy]

def clearDenominatorsSubst {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem bounded_and_eval_clear_denominators {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : UnivariateCoefficientBound g B) (hA : ∀ l, UnivariateCoefficientBound g (A l))
    (hBA : ∀ l, evalAtRoot c t ϑ B * x l = evalAtRoot c t ϑ (A l)) {Q : MvPolynomial
        (γ ⊕ ι) ℤ}
    (hQ : Bounded2 g Q) :
    Bounded2 (10 * (g + 1) ^ 2) (aeval (clearDenominatorsSubst B A) (homogenizeToDegree6 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (clearDenominatorsSubst B A) (homogenizeToDegree6 Q g)) =
        evalAtRoot c t ϑ B ^ g * evalParamsAndVars c x Q := by
  constructor
  · refine DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_
      (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_aeval (bounded_homogenize_to_degree hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega)
        (bounded_option_equiv_left_symm2 hB)
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
            (bounded_option_equiv_left_symm2 hB)
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _))
    · exact DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
        (by omega) (bounded_option_equiv_left_symm2 (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (clearDenominatorsSubst B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalAtRoot c t ϑ B) fun i =>
            evalAtRoot c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact aeval_option_equiv_left_symm c t ϑ B
      · simp only [clearDenominatorsSubst, Option.elim_some, Sum.elim_inl, map_mul, aeval_option_equiv_left_symm,
            aeval_X]
      · simp only [clearDenominatorsSubst, Option.elim_some, Sum.elim_inr, aeval_option_equiv_left_symm, hBA]
    rw [this, aeval_homogenize_scaled hQ.1, eval_pair_eq_aeval2]

theorem aeval_rename_inl2 {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (ArithBounds.FrameSpecialization.jointAssignment c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) =
        evalParamsAndVars c x p := by
  rw [aeval_rename, eval_pair_eq_aeval2]
  rfl

theorem aeval_embedded_univariate {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (ArithBounds.FrameSpecialization.jointAssignment c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option
        Φ)).toRingHom
      (X (Sum.inr none))) = evalAtRoot c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalAtRoot]
  congr 1
  · ext q
    · simp [evalParamsAndVars]
    · exact aeval_rename_inl2 c x Θ v (X _)
  · simp [ArithBounds.FrameSpecialization.jointAssignment]

theorem aeval_rename_coeffs_and_coordinates {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (ArithBounds.FrameSpecialization.jointAssignment c x Θ v) (rename (Sum.elim
        (fun j => Sum.inl (Sum.inl j)) fun l =>
      Sum.inr (some (co l))) p) = evalParamsAndVars c (v ∘ co) p := by
  rw [aeval_rename, eval_pair_eq_aeval2]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem six_mul_add_eleven_le_scaled_succ_sq (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem linear_factors_mul_le_scaled_succ_sq (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end BezoutDenominator2
end ArithBounds.ProjectiveEstimates.WittBounds
