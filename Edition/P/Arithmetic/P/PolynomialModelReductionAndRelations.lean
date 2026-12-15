/- Reading edition
Reduces scaled polynomials modulo model equations, encodes vanishing by divisibility by a
minimal polynomial, and constructs a bounded matrix detecting the resulting relations.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype
open scoped Nat Matrix

section TranscendenceBasisAlgSize
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem bounded_mono177 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_zero : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h

private theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := polynomial_bound_properties2 σ σ 0 0 0 0
  exact h i

private theorem bounded_const3 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h m hm

private theorem bounded_neg2 (hP : Bounded2 g P) : Bounded2 g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g P P
  exact h hP

private theorem bounded_mul45 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g' P Q
  exact h hP hQ

private theorem bounded_pow (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g P P
  exact h hP k

private theorem bounded_aeval {τ : Type} (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g' P 0
  exact h hP f hf

private theorem bounded_sum20 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact (h s f hf).1

private theorem bounded_prod20 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) : Bounded2 (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ τ g g 0 0
  exact (h s f hf).2

private theorem univariate_coeff_bound_of_bounded3 (R : MvPolynomial (Option σ) ℤ) (hR : Bounded2 g R) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h R hR

private theorem bounded_of_univariate_coeff_bound2 (R : MvPolynomial (Option σ) ℤ)
    (hR : UnivariateCoefficientBound g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h R hR

private theorem univariate_coeff_bound_const (hP : Bounded2 g P) : UnivariateCoefficientBound g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, bounded_zero]

private theorem bounded_option_equiv_symm {p : Polynomial (MvPolynomial σ ℤ)} (hp : UnivariateCoefficientBound g p) :
    Bounded2 (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  bounded_of_univariate_coeff_bound2 _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem coeff_bound_of_bounded_option_symm {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : Bounded2 g ((optionEquivLeft ℤ σ).symm p)) : UnivariateCoefficientBound g p := by
  simpa using univariate_coeff_bound_of_bounded3 _ hp

private theorem bounded_nsmul_X {n : ℕ} (hn : n ≤ g) (i : σ) :
    Bounded2 (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine bounded_mul45 (bounded_const3 _ ?_) (bounded_X i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end TranscendenceBasisAlgSize

namespace ImportedModel
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ImportedModel g w)

def scaledEquation (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem scaled_equation_mem_ker (l : ι) : M.scaledEquation l ∈ differenceChartEquations w := M.eqnEval l

theorem nat_degree_remainder_lt (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.monic2 l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem pow_sub_remainder_mem_span (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.scaledEquation) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def scaledMonomialSum (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem expansion_linear_combination (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.scaledMonomialSum (fun β => r * a β + r' * a' β) = aeval M.base r * M.scaledMonomialSum a + aeval M.base r' * M.scaledMonomialSum a' := by
  simp only [scaledMonomialSum, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem expansion_sum_mul {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.scaledMonomialSum (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.scaledMonomialSum (fun β => c β j) := by
  simp only [scaledMonomialSum, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def reducedMonomialCoeff (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem prod_remainders_eq_expansion (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.scaledMonomialSum (M.reducedMonomialCoeff u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.nat_degree_remainder_lt l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, reducedMonomialCoeff, map_prod]

theorem scaled_monomial_sub_reduction_mem_span (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.scaledMonomialSum (fun β => C c * M.reducedMonomialCoeff u β) ∈
      Ideal.span (Set.range M.scaledEquation) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.scaledMonomialSum (fun β => C c * M.reducedMonomialCoeff u β) = C c * M.scaledMonomialSum (M.reducedMonomialCoeff u) := by
    simp only [scaledMonomialSum, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.scaledMonomialSum (M.reducedMonomialCoeff u) ∈
      Ideal.span (Set.range M.scaledEquation) := by
    rw [← M.prod_remainders_eq_expansion, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.pow_sub_remainder_mem_span l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem exists_scaled_expansion_mod_equations (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.scaledMonomialSum a ∈ Ideal.span (Set.range M.scaledEquation) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.scaled_monomial_sub_reduction_mem_span u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.expansion_linear_combination, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.scaledMonomialSum a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.scaledMonomialSum a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.scaledMonomialSum a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.scaledMonomialSum a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end ImportedModel

private theorem sum_exponents_le_card_mul {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace ImportedModel
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ImportedModel g w)

abbrev baseValues : Fin M.dim → K := fun k => aeval w (M.base k)

theorem aeval_base_comp (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.baseValues p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def primitiveEval : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem primitive_eval_apply (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.primitiveEval q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem primitive_eval_C (p : MvPolynomial (Fin M.dim) ℤ) : M.primitiveEval (Polynomial.C p) = aeval M.baseValues p := by
  rw [primitive_eval_apply, Polynomial.eval₂_C]
  exact M.aeval_base_comp p

theorem primitive_eval_num (l : ι) : M.primitiveEval (M.num l) = aeval M.baseValues M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [primitive_eval_apply, ← h]
  exact congrArg (· * w l) (M.aeval_base_comp M.den)

theorem aeval_den_ne_zero : aeval M.baseValues M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def clearedMonomial2 (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def clearedMonomialSum (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.clearedMonomial2 β

theorem primitive_eval_homogenized_sum (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.primitiveEval (M.clearedMonomialSum a) = aeval M.baseValues M.den ^ (card ι * g) * aeval w (M.scaledMonomialSum a) := by
  simp only [clearedMonomialSum, scaledMonomialSum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [clearedMonomial2, map_mul, map_pow, map_prod, primitive_eval_C, primitive_eval_num, nsmul_eq_mul, map_natCast,
    aeval_X, M.aeval_base_comp]
  have hs := sum_exponents_le_card_mul β
  set δ := aeval M.baseValues M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem expansion_mem_ker_iff_minimal_dvd (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.scaledMonomialSum a ∈ differenceChartEquations w ↔ M.minimal ∣ M.clearedMonomialSum a := by
  rw [← M.minimal_dvd, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.primitiveEval (M.clearedMonomialSum a) = 0
  rw [primitive_eval_homogenized_sum, mul_eq_zero, or_iff_right (pow_ne_zero _ M.aeval_den_ne_zero)]

end ImportedModel

def quotientCoeffCount (g c : ℕ) : ℕ := c * g * g + 1

def relationCoeffCount (g c : ℕ) : ℕ := c * g * g + g + 1

namespace ImportedModel
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ImportedModel g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem homogenized_term_degree_le (β : ι → Fin (g + 1)) : (M.clearedMonomial2 β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (sum_exponents_le_card_mul β))

def relationPolynomial (x : (ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.clearedMonomial2 β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem relation_polynomial_degree_lt (x : (ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.relationPolynomial x).natDegree < relationCoeffCount g (card ι) := by
  have hDegLt12 := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.homogenized_term_degree_le β)) ?_
    unfold relationCoeffCount
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold quotientCoeffCount at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold relationCoeffCount
      omega

def relationMatrix : Matrix (Fin (relationCoeffCount g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.clearedMonomial2 β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem mul_vec_eq_relation_coeff (x : (ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (relationCoeffCount g (card ι))) : (M.relationMatrix *ᵥ x) i = (M.relationPolynomial x).coeff i := by
  rw [relationPolynomial, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, relationMatrix, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem mul_vec_eq_zero_iff_relation_zero (x : (ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.relationMatrix *ᵥ x = 0 ↔ M.relationPolynomial x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < relationCoeffCount g (card ι)
    · rw [← M.mul_vec_eq_relation_coeff x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.relation_polynomial_degree_lt x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.mul_vec_eq_relation_coeff, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem expansion_mem_ker_of_mul_vec_zero (x : (ι → Fin (g + 1)) ⊕ Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.relationMatrix *ᵥ x = 0) : M.scaledMonomialSum (fun β => x (.inl β)) ∈ differenceChartEquations w := by
  rw [M.expansion_mem_ker_iff_minimal_dvd]
  have h' := sub_eq_zero.mp ((M.mul_vec_eq_zero_iff_relation_zero x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [clearedMonomialSum, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_mul_vec_zero_of_expansion_mem (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.scaledMonomialSum a ∈ differenceChartEquations w) :
    ∃ s : Fin (quotientCoeffCount g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.relationMatrix *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.expansion_mem_ker_iff_minimal_dvd a).mp h
  have hdeg : r.natDegree < quotientCoeffCount g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [quotientCoeffCount]
    · have h1 := Polynomial.Monic.natDegree_mul' M.minimal_monic hr0
      have h2 : (M.clearedMonomialSum a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.homogenized_term_degree_le β)
      rw [hr, h1] at h2
      unfold quotientCoeffCount
      omega
  refine ⟨fun j => r.coeff j, (M.mul_vec_eq_zero_iff_relation_zero _).mpr ?_⟩
  have hsum : ∑ j : Fin (quotientCoeffCount g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ hdeg]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [relationPolynomial, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, clearedMonomialSum, sub_self]

end ImportedModel

def scaledEquationBound (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def clearedMonomialSizeBound (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def relationMatrixSizeBound (g c : ℕ) : ℕ := g + relationCoeffCount g c + ((g + 1) ^ c + quotientCoeffCount g c) + (g + clearedMonomialSizeBound g c)

def expansionBound (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace ImportedModel
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ImportedModel g w)

theorem bounded_scaled_equation (l : ι) : Bounded2 (scaledEquationBound g) (M.scaledEquation l) := by
  obtain ⟨-, hlead, hbase, -, hCoeffDeg6, -⟩ := M.size
  rw [scaledEquation, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hCoeffDeg6 l).1.1)]
  have h := bounded_sum20 (Finset.range (g + 1)) _ fun i hi => bounded_mul45
    (bounded_aeval ((hCoeffDeg6 l).1.2 i) M.base hbase)
    (bounded_mono177 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (bounded_pow (bounded_nsmul_X hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem homogenized_term_coeff_bound (β : ι → Fin (g + 1)) : UnivariateCoefficientBound (clearedMonomialSizeBound g (card ι)) (M.clearedMonomial2 β) := by
  obtain ⟨-, hlead, -, -, hCoeffDeg6, -, hden⟩ := M.size
  refine coeff_bound_of_bounded_option_symm ?_
  simp only [clearedMonomial2, map_mul, map_pow, map_prod]
  have hC : Bounded2 g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    bounded_const3 _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have hPowBound8 : ∀ l, Bounded2 (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    bounded_mono177 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (bounded_pow (bounded_mul45 (bounded_option_equiv_symm (univariate_coeff_bound_const hC)) (bounded_option_equiv_symm (hCoeffDeg6 l).2)) _)
  have hProdBound := bounded_prod20 Finset.univ _ fun l _ => hPowBound8 l
  rw [Finset.card_univ] at hProdBound
  have hPow5 := bounded_mono177 (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (bounded_pow (bounded_option_equiv_symm (univariate_coeff_bound_const hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact bounded_mul45 hPow5 hProdBound

theorem small_relation_matrix : Small2 (relationMatrixSizeBound g (card ι)) M.relationMatrix := by
  obtain ⟨hdim, -, -, -, -, hDegLt12, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold relationMatrixSizeBound
    omega
  · rcases j with β | j
    · exact bounded_mono177 (by unfold relationMatrixSizeBound; omega) ((M.homogenized_term_coeff_bound β).2 i)
    · refine bounded_mono177 (show g ≤ relationMatrixSizeBound g (card ι) by unfold relationMatrixSizeBound; omega) ?_
      simp only [relationMatrix, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [bounded_neg2 (hDegLt12.2 _), bounded_neg2 bounded_zero]

theorem bounded_expansion {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, Bounded2 b (a β)) :
    Bounded2 (expansionBound g (card ι) b) (M.scaledMonomialSum a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := bounded_sum20 Finset.univ _ fun β (_ : β ∈ Finset.univ) => bounded_mul45
    (bounded_aeval (ha β) M.base hbase)
    (by
      have := bounded_prod20 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        bounded_mono177 (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (bounded_pow (bounded_nsmul_X (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end ImportedModel

end ArithmeticCore.Specialization12
