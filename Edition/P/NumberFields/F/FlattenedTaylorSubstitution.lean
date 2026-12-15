/- Reading edition
Uses frequency profiles and vanishing below specified degrees to express low-degree
coefficients of substituted Taylor expansions through derivatives indexed by small
nonempty subsets.
-/

import P.NumberFields.W.WeightedTaylorShiftStatements

noncomputable section
namespace ArithmeticCore.NumberFields.FlattenedTaylor
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev blockIndex2 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def blockMultiDegree (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (blockIndex2 j) 1

def profileSubset (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem frequency_profile_apply (J : Finset (Fin (r * k))) (i : Fin r) :
    blockMultiDegree J i = (J.filter fun j => blockIndex2 j = i).card := by
  simp [blockMultiDegree, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem frequency_profile_degree (J : Finset (Fin (r * k))) : (blockMultiDegree J).degree = J.card := by
  simp [blockMultiDegree, map_sum]

theorem frequency_profile_prod {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (blockMultiDegree J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (blockIndex2 j) := by
  rw [blockMultiDegree, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem frequency_profile_subset {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    blockMultiDegree (profileSubset (k := k) μ) = μ := by
  ext i
  rw [frequency_profile_apply]
  have : ((profileSubset (k := k) μ).filter fun j => blockIndex2 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [profileSubset, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem mem_positive_degree_range {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ positiveDegreeIndicesBelow r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [positiveDegreeIndicesBelow, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem frequency_profile_mem_degree_range {m : ℕ} (I : NonemptySmallSubsets m (r * k)) : blockMultiDegree I.1 ∈ positiveDegreeIndicesBelow r m := by
  rw [mem_positive_degree_range, frequency_profile_degree]
  exact I.2

def VanishesBelow2 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem VanishesBelow2.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : VanishesBelow2 a p) (hq : VanishesBelow2 b q) : VanishesBelow2 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem vanishes_below_zero2 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : VanishesBelow2 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem vanishes_below_one_of_constant_zero2 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : VanishesBelow2 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem vanishes_below_pow {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : VanishesBelow2 1 p) (n : ℕ) : VanishesBelow2 n (p ^ n) := by
  induction n with
  | zero => exact vanishes_below_zero2 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def substitutionCoeff {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem aeval_monomial_vanishes_below {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    VanishesBelow2 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact vanishes_below_zero2 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (vanishes_below_pow (vanishes_below_one_of_constant_zero2 (hΦ i)) _).mul ih

theorem substitution_coeff_eq_zero {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    substitutionCoeff Φ μ ν = 0 :=
  aeval_monomial_vanishes_below hΦ ν μ h

theorem monomial_eq_const_mul_unit_monomial {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_monomial {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * substitutionCoeff Φ μ ν := by
  rw [monomial_eq_const_mul_unit_monomial, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, substitutionCoeff]

theorem coeff_aeval_sum_low_degrees {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ positiveDegreeIndicesBelow r m, T.coeff ν * substitutionCoeff Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [mem_positive_degree_range, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [substitution_coeff_eq_zero hΦ (by omega), mul_zero]

section FieldSection3
variable {F : Type} [Field F]

def flattenedCoeff (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * squarefreeMonomialDerivative (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def flattenedPolynomial (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (blockMultiDegree J) (c J)

theorem taylor_frequency_monomial (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    taylorExpansion s (monomial (blockMultiDegree J) a) =
      ∑ I ∈ J.powerset, monomial (blockMultiDegree I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (blockIndex2 j)) := by
  rw [taylorExpansion, aeval_monomial, frequency_profile_prod]
  have hShiftEq : ∀ j : Fin (r * k),
      (C (s (blockIndex2 j)) + X (blockIndex2 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (blockIndex2 j) + C (s (blockIndex2 j)) := fun _ => add_comm _ _
  simp only [hShiftEq]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (blockIndex2 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (blockMultiDegree I) 1 := by
    rw [blockMultiDegree, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem taylor_flattened_polynomial (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    taylorExpansion s (flattenedPolynomial c) = ∑ I, monomial (blockMultiDegree I) (flattenedCoeff s c I) := by
  have h1 : taylorExpansion s (flattenedPolynomial c) = ∑ J, taylorExpansion s (monomial (blockMultiDegree J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [taylor_frequency_monomial, flattenedCoeff, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have hPowersetEq : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [hPowersetEq, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold squarefreeMonomialDerivative
  split_ifs
  · rfl
  · simp

theorem flattened_eq_aeval (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (flattenedPolynomial c) := by
  rw [value2, flattenedPolynomial, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, frequency_profile_prod, squarefreeMonomialDerivative, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_aeval_taylor_flattened {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (taylorExpansion s (flattenedPolynomial c))).coeff μ =
      ∑ I : NonemptySmallSubsets m (r * k), substitutionCoeff Φ μ (blockMultiDegree I.1) * flattenedCoeff s c I.1 := by
  rw [taylor_flattened_polynomial, map_sum, coeff_sum]
  simp_rw [coeff_aeval_monomial, mul_comm (flattenedCoeff s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : flattenedCoeff s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [substitution_coeff_eq_zero hΦ (by rw [frequency_profile_degree]; omega), zero_mul]

end FieldSection3

end ArithmeticCore.NumberFields.FlattenedTaylor
