/- Reading edition
Uses coefficientwise division and uniqueness of representatives below the modulus degree
to construct bounded polynomial representatives with congruence witnesses.
-/

import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives
open Polynomial

private theorem exists_div_mod_coeffwise {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem eq_of_dvd_sub_of_degree_lt {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem bounded_representatives_of_wt_rules (h0 : WeightedMulStatement) : boundedRepresentativesWithWitness := by
  unfold boundedRepresentativesWithWitness
  intro K _ _ p _ _ a N G b c Δ hA hp q qs hQAux R R' hrep hRepAux
  unfold WeightedMulStatement at h0
  obtain ⟨hmul, hAdd, hmono, hdt, hDerivative, hCongr, hPowRestrict, hMonomial⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨hRepLeft, hRepRight⟩ := hRepAux
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have hGNeOne : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have hExpandEq : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have hNonemptyAux : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.degree_lt_norm_natDegree
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have hDeltaPowNeZero : Δ ^ p ≠ 0 := fun h => hNonemptyAux (by rw [h, natDegree_zero])
  rw [← hExpandEq] at hRepLeft hRepRight
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have hOneLeCastA : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have hPANNonneg : (0 : ℤ) ≤ p * a * N := by positivity
  have hOneLeProd : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have hOmega2 : (0 : ℤ) ≤ pPlusCeilDivTwice p N := Nat.cast_nonneg _
  have hLaurentOne : LaurentPoly a 0 (1 : K[X][X]) := by simpa using hMonomial 0 0
  have hLaurentPow : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), LaurentPoly a n x → LaurentPoly a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using hLaurentOne
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have hLaurentDerivative : LaurentPoly a (a * N - a) (derivative G) := hDerivative _ _ hA.ternaryWittCoeff
  have hLaurentDt : LaurentPoly a (a * N - 1) (coeffwiseDerivative2 G) := hdt _ _ hA.ternaryWittCoeff
  have hLaurentCancelDeltaPow : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → LaurentPoly a n Y →
      LaurentPoly a (n - (Δ ^ p).natDegree) x := fun n x Y hMulEqY hY =>
    (hPowRestrict (n - (Δ ^ p).natDegree) (Δ ^ p) x hDeltaPowNeZero).1 (by rw [sub_add_cancel, hMulEqY]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := exists_div_mod_coeffwise ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have hLaurentRho : LaurentPoly a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hNonemptyAux
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hGNeOne
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hMkModMonic : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have hMkEq := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hMkModMonic] at e1 e2 hMkEq
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul hDeltaPowNeZero]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hMkModMonic]
    linear_combination e1 + AdjoinRoot.mk G c * hMkEq
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hMkModMonic]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * hMkEq
  have ht : C (Δ ^ p) * ((hQAux - coeffwiseDerivative2 G ^ p * m) %ₘ G) = (R' + coeffwiseDerivative2 G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, hMkModMonic]
    linear_combination e2 + AdjoinRoot.mk G (coeffwiseDerivative2 G) ^ p * hMkEq
  have hWeightEq : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (hMkModMonic x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (hQAux - coeffwiseDerivative2 G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [hExpandEq]; linarith) hLaurentRho, by rw [hq]; exact hWeightEq _, by rw [hs]; exact hWeightEq _, by rw [ht]; exact hWeightEq _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hMkModMonic]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hMkModMonic]
    linear_combination e2 - AdjoinRoot.mk G (coeffwiseDerivative2 G) ^ p * AdjoinRoot.mk G m * hD
  · have hLaurent3 : LaurentPoly a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) hRepLeft
    have W := hLaurentCancelDeltaPow _ _ _ hq (hCongr N _ G _ hG hA.deg hA.ternaryWittCoeff (hAdd _ _ _ hLaurent3 (hmul _ _ _ _ hA.laurentBound hLaurentRho)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.wittDen; push_cast; nlinarith
  · have W := hLaurentCancelDeltaPow _ _ _ hs (hCongr N _ G _ hG hA.deg hA.ternaryWittCoeff (hmul _ _ _ _ (hLaurentPow p _ _ hLaurentDerivative) hLaurentRho)).1
    refine hmono _ _ _ ?_ W
    unfold D.wittDen; push_cast; nlinarith
  · have hLaurent3 : LaurentPoly a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) hRepRight
    have W := hLaurentCancelDeltaPow _ _ _ ht
      (hCongr N _ G _ hG hA.deg hA.ternaryWittCoeff (hAdd _ _ _ hLaurent3 (hmul _ _ _ _ (hLaurentPow p _ _ hLaurentDt) hLaurentRho)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.wittDen; push_cast; nlinarith

end ArithmeticCore.EffectiveDiophantineBounds
