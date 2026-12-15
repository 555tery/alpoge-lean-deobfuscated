/- Reading edition
Develops polynomial homogenization, chart pullback bounds, vanishing transfer under
algebraic independence, and joint-assignment evaluation lemmas to prove frame
specialization from bounded inverses at roots.
-/

import P.Arithmetic.M.MinimalFactorAndRegularLift
import P.Vojta.M.MultivariatePolynomialSizeBounds

section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.WittConstruction
  ArithmeticCore.V.FrameSpecialization
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open Fintype (card)

namespace InverseConstruction

theorem aeval_sum_elim_eq {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c x p = aeval (Sum.elim c x) p := by
  rw [aeval_def, algebraMap_int_eq]
  rfl

theorem aeval_option_eq2 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (R : MvPolynomial (Option (γ ⊕ ι)) ℤ) :
    evalCoeffPoly c x Θ (optionEquivLeft ℤ _ R) = aeval (fun o => o.elim Θ (Sum.elim c x)) R := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    simp only [evalCoeffPoly, optionEquivLeft_C, Polynomial.eval₂_C, algHom_C, algebraMap_int_eq]
    simp [evalParamsVars]
  | add p q hp hq => simp [evalCoeffPoly, map_add] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evalCoeffPoly, map_mul, Polynomial.eval₂_mul] at *
    rw [hp]
    cases i with
    | none => simp [optionEquivLeft_X_none]
    | some j => simp [optionEquivLeft_X_some, aeval_sum_elim_eq]

theorem aeval_mul_of_is_homogeneous4 {σ S : Type} [CommRing S] {P : MvPolynomial σ ℤ} {k : ℕ}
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

theorem eval_of_total_degree_le {σ S : Type} [CommRing S] {Q : MvPolynomial σ ℤ} {n : ℕ}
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
  rw [this, aeval_mul_of_is_homogeneous4 (homogeneousComponent_isHomogeneous k Q), ← mul_assoc]
  change d ^ (n - k) * d ^ k * _ = _
  rw [pow_sub_mul_pow d (by rw [Finset.mem_range] at hk; omega)]

theorem bounded_pow_coeff {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q)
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

theorem bounded_polynomial_transform {σ : Type} {g : ℕ} {Q : MvPolynomial σ ℤ} (hQ : Bounded2 g Q) :
    Bounded2 (3 * g + 1) (homogenizeToDegree6 Q g) := by
  have h := bounded_sum15 (Finset.range (g + 1))
    (fun k => (X none ^ (g - k) * rename some (homogeneousComponent k Q) :
        MvPolynomial (Option σ) ℤ))
    (g := g + g) fun k _ => polynomial_bound_mono (by omega)
      (bounded_mul35 (bounded_pow (bounded_X none) (g - k))
          (bounded_rename20 (bounded_pow_coeff hQ k) some))
  rw [Finset.card_range] at h
  exact polynomial_bound_mono (by omega) h

theorem algebraic_independence_lift {F K S γ ι : Type} [Field F] [Field K] [Algebra F K]
    [CommRing S]
    (c : γ → F) (t : ι → K) (ht : AlgebraicIndependent F t) (c' : γ → S) (T : ι → S)
    (hc : VanishesOnIdeal (differenceChartEquations c) c') {f : MvPolynomial (γ ⊕ ι) ℤ}
    (hf : evalParamsVars (algebraMap F K ∘ c) t f = 0) : evalParamsVars c' T f = 0 := by
  let ψ : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι (MvPolynomial γ ℤ) :=
    eval₂Hom (C.comp (Int.castRingHom _)) (Sum.elim (fun j => C (X j)) X)
  have key : ∀ (R : Type) [CommRing R] (a : γ → R) (z : ι → R) (p : MvPolynomial (γ ⊕ ι) ℤ),
      evalParamsVars a z p = eval₂ (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z (ψ p) := by
    intro R _ a z p
    have : (evalParamsVars a z : MvPolynomial (γ ⊕ ι) ℤ →+* R) =
        (eval₂Hom (aeval a : MvPolynomial γ ℤ →ₐ[ℤ] R).toRingHom z).comp ψ := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
      · simp [evalParamsVars, ψ]
      · cases i <;> simp [evalParamsVars, ψ]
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

theorem eval_at_root_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (fun o => o.elim Θ (Sum.elim c x)) ((optionEquivLeft ℤ _).symm p) = evalCoeffPoly c x Θ p := by
  rw [← aeval_option_eq2, AlgEquiv.apply_symm_apply]

theorem aeval_rename_some_eq_eval_params_vars {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) : aeval (fun o => o.elim Θ (Sum.elim c x)) (rename some p) =
        evalParamsVars c x p := by
  rw [aeval_rename, aeval_sum_elim_eq]
  rfl

theorem aeval_of_bounded {σ : Type} {N : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : UnivariateCoefficientBound N p) :
    Bounded2 (2 * N + 1) ((optionEquivLeft ℤ σ).symm p) :=
  bounded_of_option_equiv_left_coeff_bound (by rwa [AlgEquiv.apply_symm_apply])

theorem univariate_coefficient_bound_derivative5 {σ : Type} {g : ℕ} {W : Polynomial (MvPolynomial σ ℤ)}
    (hW : UnivariateCoefficientBound g W) :
    UnivariateCoefficientBound (2 * g) (Polynomial.derivative W) := by
  refine ⟨(Polynomial.natDegree_derivative_le W).trans (by have := hW.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h : W.coeff (k + 1) = 0
  · rw [h, zero_mul]
    exact bounded_zero _
  have hk : k + 1 ≤ g := (Polynomial.le_natDegree_of_ne_zero h).trans hW.1
  have hC : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
  rw [hC, two_mul]
  exact bounded_mul35 (hW.2 (k + 1)) (bounded_c_of_nat_abs_le2
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))

theorem specialized_polynomial_bound {K γ ι : Type} [Field K] [CharZero K] (c : γ → K)
    (x : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hWAux : W.Monic) (hW : evalCoeffPoly c x ϑ W = 0)
    (hBelowFind : IsMinimalForEvaluation c x ϑ W) : evalCoeffPoly c x ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : W.natDegree ≠ 0 := fun h0 => by
    rw [hWAux.natDegree_eq_zero] at h0
    rw [h0] at hW
    simp [evalCoeffPoly] at hW
  have := hBelowFind _ (Polynomial.degree_derivative_lt hWAux.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn),
      hWAux.coeff_natDegree] at this
  simp [evalParamsVars] at this
  exact_mod_cast this

theorem thousand_mul_succ_sq_le_growth2 {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : 1000 * (b + 1) ^ 2 ≤ G b := by
  have h1 : (b + 2) ^ 12 ≤ baseGrowth a b :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le a])).trans
        (Nat.pow_le_pow_left (by omega) _)
  have h2 : 2 ^ 10 ≤ (b + 2) ^ 10 := Nat.pow_le_pow_left (by omega) _
  have h3 : (b + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have h4 : (b + 2) ^ 12 = (b + 2) ^ 2 * (b + 2) ^ 10 := by ring
  have := hG.2 b
  nlinarith

theorem exists_bounded_quotient_of_inverse_at_root {G : ℕ → ℕ} (inverse : BoundedInverseAtRoot G) {K γ : Type} {s N : ℕ} [Field K]
    (c : γ → K)
    (t : Fin s → K) (ϑ : K) {W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hWAux : W.Monic)
    (hW : UnivariateCoefficientBound N W)
    (hEvalW : evalCoeffPoly c t ϑ W = 0) (hBelowFind : IsMinimalForEvaluation c t ϑ W) {y : K}
    {b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ}
    (h₁ : Bounded2 N b₁) (h₂ : Bounded2 N b₂) (h0 : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ ≠ 0)
    (hy : aeval (fun o => o.elim ϑ (Sum.elim c t)) b₂ * y =
        aeval (fun o => o.elim ϑ (Sum.elim c t)) b₁) :
    ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ) (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 (G N) D ∧
      Bounded2 (2 * G N + 1 + N) P ∧ evalParamsVars c t D ≠ 0 ∧
      evalParamsVars c t D * y = aeval (fun o => o.elim ϑ (Sum.elim c t)) P := by
  obtain ⟨q, b', hq, hb', hInverseRelation, hInverseBound⟩ := inverse N K γ (Fin s) c t ϑ W (optionEquivLeft ℤ _ b₂) hWAux hW
    (univariate_bound_option_equiv_left h₂) hEvalW hBelowFind (by rwa [aeval_option_eq2])
  refine ⟨q, (optionEquivLeft ℤ _).symm b' * b₁, hq,
      bounded_mul35 (aeval_of_bounded hb') h₁, hInverseRelation, ?_⟩
  rw [map_mul, eval_at_root_eq_aeval, hInverseBound, aeval_option_eq2, mul_assoc, hy]

def homogeneousCoordinateSubstitution {γ ι : Type} {s : ℕ} (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Option (γ ⊕ ι) →
        MvPolynomial (Option (γ ⊕ Fin s)) ℤ :=
  fun o => o.elim ((optionEquivLeft ℤ _).symm B)
    (Sum.elim (fun j => (optionEquivLeft ℤ _).symm B * X (some (Sum.inl j))) fun l =>
        (optionEquivLeft ℤ _).symm (A l))

theorem eval_relation_at_root {K γ ι : Type} [CommRing K] {s g : ℕ} (c : γ → K) (x : ι → K)
    (t : Fin s → K) (ϑ : K)
    {B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} {A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hB : UnivariateCoefficientBound g B) (hA : ∀ l, UnivariateCoefficientBound g (A l))
    (hBA : ∀ l, evalCoeffPoly c t ϑ B * x l = evalCoeffPoly c t ϑ (A l)) {Q : MvPolynomial (γ ⊕ ι) ℤ}
    (hQ : Bounded2 g Q) :
    Bounded2 (10 * (g + 1) ^ 2) (aeval (homogeneousCoordinateSubstitution B A) (homogenizeToDegree6 Q g)) ∧
      aeval (fun o => o.elim ϑ (Sum.elim c t)) (aeval (homogeneousCoordinateSubstitution B A) (homogenizeToDegree6 Q g)) =
        evalCoeffPoly c t ϑ B ^ g * evalParamsVars c x Q := by
  constructor
  · refine polynomial_bound_mono ?_ (bounded_aeval (bounded_polynomial_transform hQ) _
        (g' := 2 * g + 2) fun o => ?_)
    · nlinarith
    rcases o with _ | j | l
    · exact polynomial_bound_mono (by omega) (aeval_of_bounded hB)
    · exact polynomial_bound_mono (by omega) (bounded_mul35 (aeval_of_bounded hB) (bounded_X _))
    · exact polynomial_bound_mono (by omega) (aeval_of_bounded (hA l))
  · rw [← AlgHom.comp_apply, comp_aeval]
    have : (fun o => aeval (fun o => o.elim ϑ (Sum.elim c t)) (homogeneousCoordinateSubstitution B A o)) =
        fun o : Option (γ ⊕ ι) => o.elim (evalCoeffPoly c t ϑ B) fun i =>
            evalCoeffPoly c t ϑ B * Sum.elim c x i := by
      funext o
      rcases o with _ | j | l
      · exact eval_at_root_eq_aeval c t ϑ B
      · simp only [homogeneousCoordinateSubstitution, Option.elim_some, Sum.elim_inl, map_mul, eval_at_root_eq_aeval,
            aeval_X]
      · simp only [homogeneousCoordinateSubstitution, Option.elim_some, Sum.elim_inr, eval_at_root_eq_aeval, hBA]
    rw [this, eval_of_total_degree_le hQ.1, aeval_sum_elim_eq]

theorem eval_model_polynomial {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval (frameValues c x Θ v) (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ) p) = evalParamsVars c x p := by
  rw [aeval_rename, aeval_sum_elim_eq]
  rfl

theorem aeval_params_and_vars {γ ι Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S)
    (p : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    aeval (frameValues c x Θ v) (p.eval₂ (rename (Sum.inl : γ ⊕ ι → (γ ⊕ ι) ⊕ Option Φ)).toRingHom
        (X (Sum.inr none))) =
      evalCoeffPoly c x Θ p := by
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, evalCoeffPoly]
  congr 1
  · ext q
    · simp [evalParamsVars]
    · exact eval_model_polynomial c x Θ v (X _)
  · simp [frameValues]

theorem specialize_eval {γ ι ι' Φ S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (Θ : S) (v : Φ → S)
    (co : ι' → Φ) (p : MvPolynomial (γ ⊕ ι') ℤ) :
    aeval (frameValues c x Θ v) (rename (Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l =>
        Sum.inr (some (co l))) p) =
      evalParamsVars c (v ∘ co) p := by
  rw [aeval_rename, aeval_sum_elim_eq]
  congr 2
  funext i
  rcases i with j | l <;> rfl

theorem linear_le_quadratic_bound (g : ℕ) : 6 * g + 11 ≤ 1000 * (g + 1) ^ 2 := by nlinarith

theorem linear_factors_le_quadratic (y : ℕ) : (8 * y + 17) * (3 * y + 1) ≤ 1000 * (y + 1) ^ 2 := by nlinarith

end InverseConstruction
open InverseConstruction in
theorem relative_height_model : relativeHeightModel := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      hWAux hind hx0
    hnd hEvalW hBelowFind hBNe hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := evalParamsVars c' x θ with hTheta13
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hKNeZero, hThetaAddKNeZero, hKAbsLe⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := specialized_polynomial_bound c' t ϑ hWAux hEvalW hBelowFind
  let N₁ := 10 * (g + 1) ^ 2
  let isBoundedQuot : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded2 N₁ b₁ ∧
      Bounded2 N₁ b₂ ∧
    ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have hBoundedOne : ∀ N, Bounded2 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using bounded_c_of_nat_abs_le2 (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded2 N₁ p → isBoundedQuot (ev p) := fun p hp => ⟨p, 1, hp, hBoundedOne N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalCoeffPoly c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (eval_at_root_eq_aeval c' t ϑ B)
  have hBoundedPow : Bounded2 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (bounded_pow (aeval_of_bounded hB) g)
  have hLiftBounded : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ∃ b, Bounded2 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * evalParamsVars c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := eval_relation_at_root c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have hEvPowNeZero : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hBNe
  have hEvalProp : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → isBoundedQuot (evalParamsVars c' x Q) := fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := hLiftBounded Q hQ
    exact ⟨b, _, hb, hBoundedPow, hEvPowNeZero, hbe.symm⟩
  have hinv : ∀ y, isBoundedQuot y → y ≠ 0 → isBoundedQuot y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let prodVars : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have hEvalProd : evalParamsVars c' x prodVars = ∏ i, t i := by simp [prodVars, evalParamsVars]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
      (fun f => evalParamsVars c' x (num f) / evalParamsVars c' x (den f)) ∪
    Finset.univ.image fun f => evalParamsVars c' x (den f)) ∪
        {∏ i, t i, ϑ + k, (k : K), evalCoeffPoly c' t ϑ (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ isBoundedQuot y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (aeval_of_bounded (hA l)),
        polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (aeval_of_bounded hB), ?_, ?_⟩
      · exact (eval_at_root_eq_aeval c' t ϑ B).trans_ne hBNe
      · exact (congrArg (· * x l) (eval_at_root_eq_aeval c' t ϑ B)).trans
          ((hBA l).trans (eval_at_root_eq_aeval c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hfCond, hfSpec⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := hLiftBounded _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := hLiftBounded _ hd
      refine ⟨div_ne_zero hfCond hfSpec, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero hEvPowNeZero hfSpec, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hEvalProp _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← hEvalProd]
      exact hEvalProp prodVars (polynomial_bound_mono (by simp; omega)
          (bounded_prod17 Finset.univ _ fun i _ => bounded_X _))
    · refine ⟨hThetaAddKNeZero, ?_⟩
      have := hconst (X none + C k) (polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (bounded_add2 (bounded_X none) (bounded_c_of_nat_abs_le2 (by simpa using hKAbsLe))))
      simpa [ev] using this
    · refine ⟨hKNeZero, ?_⟩
      have := hconst (C k) (polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded_c_of_nat_abs_le2 (g := 1) (by simpa using hKAbsLe)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (aeval_of_bounded (univariate_coefficient_bound_derivative5 hW)))
      rwa [eval_at_root_eq_aeval] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ isBoundedQuot y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hF1SubF0 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have hF0Card : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWBounded : UnivariateCoefficientBound N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => polynomial_bound_mono (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith) (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ),
      Bounded2 N₂ D ∧ Bounded2 N₂ P ∧ evalParamsVars c' t D ≠ 0 ∧ evalParamsVars c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, hDBound3⟩ := exists_bounded_quotient_of_inverse_at_root inverse c' t ϑ hWAux hWBounded hEvalW hBelowFind h₁
        h₂ h0 hy
    exact ⟨D, P, polynomial_bound_mono (by omega) hD, hP, hD0, hDBound3⟩
  choose D P hD hP hD0 hDBound3 using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hDlNe : evalParamsVars c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {evalParamsVars c' t dl, (evalParamsVars c' t dl)⁻¹}
  have hFMem : ∀ y ∈ F, y ∈ F₀ ∨ y = evalParamsVars c' t dl ∨ y = (evalParamsVars c' t dl)⁻¹ := fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hF0SubF : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hFMem y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hDlNe
    · exact inv_ne_zero hDlNe
  have hInvMemF2 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hFMem y hy with h | rfl | rfl
    · exact hF0SubF _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := evalParamsVars c' t dl) (b := (evalParamsVars c' t dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hMulRepr : ∀ f : {y // y ∈ F}, ∃ p, Bounded2 N₃ p ∧ evalParamsVars c' t dl * f.1 = ev p := by
    intro f
    rcases hFMem f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'), polynomial_bound_mono ?_
        (bounded_mul35 (hP _) (bounded_rename20 (bounded_prod17 _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← hDBound3, aeval_rename_some_eq_eval_params_vars, map_prod, map_prod,
            ← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), polynomial_bound_mono ?_ (bounded_rename20 (bounded_mul35
        (bounded_prod17 Finset.univ _ fun f' _ => hD f')
            (bounded_prod17 Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some_eq_eval_params_vars, h, map_mul]
    · refine ⟨1, hBoundedOne N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hDlNe, map_one]
  choose liftPoly2 hChosen hMulRepr using hMulRepr
  have hF1SubF : ∀ y ∈ F₁, y ∈ F := fun y hy => hF0SubF _ (hF1SubF0 _ hy)
  have hInvF1MemF : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hInvMemF2 _ (hF1SubF _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, hF1SubF _ (by simp [F₁])⟩
  let sym : Ψ → Φ := fun f => ⟨evalParamsVars c' x (num f) / evalParamsVars c' x (den f), hF1SubF _ (by simp [F₁])⟩
  let invDen : Ψ → Φ := fun f => ⟨(evalParamsVars c' x (den f))⁻¹, hInvF1MemF (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, hF1SubF _ (by simp [F₁])⟩
  let thetaAddK : Φ := ⟨ϑ + k, hF1SubF _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, hF1SubF _ (by simp [F₁])⟩
  let dlInv : Φ := ⟨(evalParamsVars c' t dl)⁻¹, by simp [F]⟩
  let derivInv : Φ := ⟨(evalCoeffPoly c' t ϑ (Polynomial.derivative W))⁻¹, hInvF1MemF (by simp [F₁])⟩
  let 𝓜 : ImportedModel γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (liftPoly2 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hInvMemF2 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      twistedBlock := fun _ => pt
      monic := ⟨hWAux, fun _ => Polynomial.monic_one⟩
      rk_le := fun _ => Nat.zero_le _
      rk_root := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, evalParamsVars c' t 𝓜.dl * f.1 = evalCoeffPoly c' t ϑ (𝓜.el f) := fun f =>
    (hMulRepr f).trans (aeval_option_eq2 c' t ϑ (liftPoly2 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      VanishesOnIdeal (differenceChartEquations c) c'' → IsUnit (evalParamsVars c'' T 𝓜.dl) → evalCoeffPoly c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsVars c'' T 𝓜.dl * v' f = evalCoeffPoly c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (frameValues c' t ϑ Subtype.val) H = 0 →
        aeval (frameValues c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' hWAux hBelowFind hEvalW hgen
      (fun f hf => algebraic_independence_lift c t hind c'' T hc hf) hu hΘ hWitness H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let relPoly : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hUniversal : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      VanishesOnIdeal (differenceChartEquations c) c'' → IsUnit (evalParamsVars c'' T 𝓜.dl) → evalCoeffPoly c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsVars c'' T 𝓜.dl * v' f = evalCoeffPoly c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness i
    have h := spec S c'' T Θ v' hc hu hΘ hWitness
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [frameValues, co, t])
    simpa [frameValues, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      VanishesOnIdeal (differenceChartEquations c) c'' → IsUnit (evalParamsVars c'' T 𝓜.dl) → evalCoeffPoly c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsVars c'' T 𝓜.dl * v' f = evalCoeffPoly c'' T Θ (𝓜.el f)) →
      v' derivInv * evalCoeffPoly c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness
    have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some derivInv)) * relPoly - 1) (by
      rw [map_sub, map_mul, map_one, aeval_params_and_vars, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_params_and_vars, aeval_X, sub_eq_zero] at h
  have hModel : ModelRelationsHold 𝓜 (differenceChartEquations c) := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hWitness), fun f => ?_,
      hUniversal S c'' T Θ v' hc hu hΘ hWitness, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [frameValues, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [frameValues, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [frameValues, pt])
      simpa [frameValues, sub_eq_zero] using h
  have complete : HasCoordinateWitnesses 𝓜 (differenceChartEquations c) := by
    refine ⟨thetaAddK, sa', dlInv, derivInv, fun S _ c'' T Θ v' hc hu hΘ hWitness =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hWitness⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness
          (X (Sum.inr (some thetaAddK)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [frameValues, thetaAddK, sa'])
      simpa [frameValues, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some dlInv)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, eval_model_polynomial, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hDlNe))
      rwa [map_sub, map_mul, map_one, eval_model_polynomial, aeval_X, sub_eq_zero] at h
  have hGGrowth := thousand_mul_succ_sq_le_growth2 hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hGGrowth b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hGGrowth g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have hG3LeG4 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hLeG4 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (linear_le_quadratic_bound g) ((hGGrowth g).trans (h12.trans (h23.trans hG3LeG4)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := linear_factors_le_quadratic _
    exact e1.trans (e2.trans ((hGGrowth _).trans hG3LeG4))
  have bounded : ImportedModelSize (G^[4] g) 𝓜 := by
    refine ⟨?_, polynomial_bound_mono ((?_ : _ ≤ N₃).trans hN₃) (bounded_prod17 Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans (by omega), fun j => polynomial_bound_mono (by omega) (hW.2 j)⟩,
      fun f => univariate_bound_option_equiv_left (polynomial_bound_mono hN₃ (hChosen f)), fun _ => bounded_zero _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨hModel, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hDlNe, hEvalW, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hWitness⟩
  refine ⟨funext (hUniversal S c'' T Θ v' hc hu hΘ hWitness), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some (invDen f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, specialize_eval, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, specialize_eval, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hWitness
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, specialize_eval, specialize_eval, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, specialize_eval, specialize_eval, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hWitness (rename ρ h)
        (by rw [specialize_eval]; exact hh)
    rwa [specialize_eval] at h'

end ArithmeticCore.ExtendedVars.PrimeDefects.RelativeHeightBounds
