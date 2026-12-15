/- Reading edition
Uses a multiplication rank lower bound in the curve algebra quotient to construct a
bounded congruence pair whose second component is not divisible by the curve polynomial.
-/

import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses
import P.Arithmetic.B.BoundedRemaindersFromRankEstimates

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial Module
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives bounded_nondivisible_pair_of_rank

theorem bounded_nondivisible_pair_of_rank (hS1 : CurveDifferentialRankLowerBound) : existsBoundedNondivisiblePair := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have hNBound : N ≠ 0 := by omega
  have hδ : 0 < Δ.natDegree := by have := hA.degree_lt_norm_natDegree; omega
  have hDeltaNeZero : Δ ≠ 0 := by
    intro h
    have h' := hA.degree_lt_norm_natDegree
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, hEMonic, hEDegree, w, hESpec⟩ := exists_monic_scalar_mul_pow hDeltaNeZero p
  have hM : E.natDegree = p * Δ.natDegree := hEDegree
  have hENeOne : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.exists_torsion_mul_eval_ne_zero)
  have hDeltaFactor : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have hBNeZero : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, hDeltaFactor, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 hDeltaNeZero)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [hESpec, map_mul, map_pow, hDeltaFactor]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, coeffModLinear G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, reduceCoeff_eq, ← degree_eq_natDegree hEMonic.ne_zero]
    exact degree_modByMonic_lt _ hEMonic
  have hlt : ∀ i x, (coeffModLinear G E i x).natDegree < E.natDegree := fun i x => by
    rw [reduceCoeff_eq]
    exact natDegree_modByMonic_lt _ hEMonic hENeOne
  have hsurj : LinearMap.range ((quotientLinearMap G I).comp (assemblePolynomial N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨coeffModLinear G E i x, hmem i x⟩, ?_⟩
    have h1 : assemblePolynomial N E.natDegree (fun i => ⟨coeffModLinear G E i x, hmem i x⟩) = coeffRemainder G E N x := by
      rw [assemblePolynomial_eq_sum, coeffRemainder]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (coeffModLinear G E i x)) N
    rw [LinearMap.comp_apply, h1, linearQuotient_apply, Ideal.Quotient.eq, ← map_sub]
    have hx := mod_monic_eval_eq hA.monic hA.deg hNBound E x
    have h2 : coeffRemainder G E N x - x = -(C E * coeffQuotient G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p)))).comp
        ((quotientLinearMap G I).comp (assemblePolynomial N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = k1_2 p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + pPlusCeilDivTwice p N + a * i))) <
      p * (N + 1) := by
    rw [card_sigma_sum]
    have hkBound5 : k1_2 p N * (8 * N) + 1 ≤ p + 8 * N := by
      have h := Nat.div_mul_le_self (p + 8 * N - 1) (8 * N)
      change (p + 8 * N - 1) / (8 * N) * (8 * N) + 1 ≤ p + 8 * N
      generalize (p + 8 * N - 1) / (8 * N) * (8 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hNBound6 : 2 * N ≤ a * (N * N) := by nlinarith
    have hp' : 30 * (a * (N * N)) < p := by nlinarith [hp]
    have hω := twice_mul_p_plus_ceil_div_le p N hNBound
    subst hk
    nlinarith
  obtain ⟨v, hWitness, hφ⟩ := exists_common_kernel_vector
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((coeffModLinear G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (assemblePolynomial N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + pPlusCeilDivTwice p N + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((coeffModLinear G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * coeffwiseDerivative2 G ^ p))).comp (assemblePolynomial N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p)))).comp
        ((quotientLinearMap G I).comp (assemblePolynomial N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = assemblePolynomial N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, linearQuotient_apply, ← hqs] at hφ
  have hCoeffVanish : ∀ i (hi : i < N), ∀ m < k + a * i,
      (coeffModLinear G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := hWitness (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hPullbackAux : ∀ i (hi : i < N), ∀ m < k + pPlusCeilDivTwice p N + a * i,
      (coeffModLinear G E i (-(b ^ p * coeffwiseDerivative2 G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := hWitness (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := mod_monic_eval_eq hA.monic hA.deg hNBound E (-(b ^ p * c) * qs)
  have hx2 := mod_monic_eval_eq hA.monic hA.deg hNBound E (-(b ^ p * coeffwiseDerivative2 G ^ p) * qs)
  have hCE2 : C E = C (Δ ^ p) * C (C w) := by rw [hESpec, map_mul]
  rw [hCE2] at hx1 hx2
  obtain ⟨qt, hqt⟩ : ∃ qt, qt = -(C (C w) * coeffQuotient G E N (-(b ^ p * coeffwiseDerivative2 G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = coeffRemainder G E N (-(b ^ p * coeffwiseDerivative2 G ^ p) * qs) := ⟨_, rfl⟩
  have hGDvd : G ∣ C (Δ ^ p) * qt - b ^ p * coeffwiseDerivative2 G ^ p * qs - R' :=
    ⟨(-(b ^ p * coeffwiseDerivative2 G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * coeffQuotient G E N (-(b ^ p * c) * qs)), qs, qt, coeffRemainder G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, hGDvd⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [coeff_polynomial_expansion] at hi ⊢
    split_ifs at hi ⊢ with hILt2
    · have h := natDegree_add_le_of_coeff_zero (hlt _ _) (hCoeffVanish i hILt2) hi
      rw [hM, hk] at h
      have h' : (((coeffModLinear G E i (-(b ^ p * c) * qs)).natDegree + (k1_2 p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', coeff_polynomial_expansion] at hi
    rw [hR', coeff_polynomial_expansion]
    split_ifs at hi ⊢ with hILt2
    · have h := natDegree_add_le_of_coeff_zero (hlt _ _) (hPullbackAux i hILt2) hi
      rw [hM, hk] at h
      have h' : (((coeffModLinear G E i (-(b ^ p * coeffwiseDerivative2 G ^ p) * qs)).natDegree + (k1_2 p N + 2 * a * N + pPlusCeilDivTwice p N + a * i) :
          ℕ) : ℤ) ≤ ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * qt - b ^ p * coeffwiseDerivative2 G ^ p * qs := by
      have h := dvd_add hGDvd hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (coeffwiseDerivative2 G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G qt := by
      apply mul_left_cancel₀ (pow_ne_zero p hBNeZero)
      simp only [map_mul, map_pow, hDeltaFactor] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end ArithmeticCore.EffectiveDiophantineBounds
