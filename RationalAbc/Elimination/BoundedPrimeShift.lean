import RationalAbc.Elimination.BoundedDerivativeOperators
import RationalAbc.Elimination.SingleCoordinateWitt

/-!
# Prime powers of Witt-coordinate derivatives

Project 11, P.M62172. Original mathematics: Alpöge–Anonymous–Claude.
Combine the bounded operator polynomial and the single-coordinate
Frobenius comparison. The full adjacent-level identity is stated for
every derivative order s, not only the first derivative.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {dep : ι → ℕ}

-- Project 11 · P.M62172 · lines 21–22
def coefficientDegreeSpan (p : ℕ) (R : Type) [CommRing R] {A : Type}
    [CommRing A] [Algebra R A] (T : WittCoordinatePolynomial A dep) (w : ι → ℕ) :
    Submodule R A :=
  Submodule.span R {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

-- Project 11 · P.M62172 · lines 27–28
theorem MultiplicativeWittPolynomial.derivative_eigen {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep} (h : MultiplicativeWittPolynomial p T)
    (I : WittMultiIndex dep) :
    wittDerivative p A I T = C (T.coeff I) * T := by
  exact derivative_eigen_of_witt_multiplicativity (h.add _) I

-- Project 11 · P.M62172 · lines 30–37
theorem MultiplicativeWittPolynomial.mul_mem_coefficientDegreeSpan
    {A : Type} [CommRing A] {T : WittCoordinatePolynomial A dep}
    (R : Type) [CommRing R] [Algebra R A] (h : MultiplicativeWittPolynomial p T)
    {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coefficientDegreeSpan p R T w)
    (hy : y ∈ coefficientDegreeSpan p R T w') :
    x * y ∈ coefficientDegreeSpan p R T (w + w') := by
  refine mul_mem_span_of_generators ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  have hc := derivative_coeff_integer_sum (p := p) I J T (Finset.Subset.refl _)
  rw [h.derivative_eigen, coeff_C_mul, mul_comm] at hc
  rw [hc]
  exact integer_derivative_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

-- Project 11 · P.M62172 · w190906.v692861
theorem multiplicative_witt_prime_shift {A : Type} [CommRing A]
    {T : WittCoordinatePolynomial A dep} (hp : (p : A) = 0)
    (h : MultiplicativeWittPolynomial p T) (l : ι) (i s : ℕ)
    (hi : i + 1 < dep l) :
    T.coeff (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s) ^ p =
      T.coeff (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) s) := by
  nontriviality A
  letI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have h1 := coeff_prime_shift h.zero (h.add (Polynomial A))
    (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s
  have h2 := congrArg (Polynomial.coeff · (s * p))
    (eval_singleCoordinate_expand (p := p) (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) p T)
  simp only [Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos] at h2
  exact h1.symm.trans (h2.trans (coeff_restrictToCoordinate _ T s))

-- Project 11 · P.M62172 · lines 48–53
theorem MultiplicativeWittPolynomial.top_coefficient_prime_power_zero
    {A : Type} [CommRing A] {T : WittCoordinatePolynomial A dep}
    (hp : (p : A) = 0) (h : MultiplicativeWittPolynomial p T)
    (v : WittCoordIdx dep) (hv : v.1.2 + 1 = dep v.1.1) {s : ℕ}
    (hs : s ≠ 0) : T.coeff (single v s) ^ p = 0 := by
  nontriviality A
  letI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← coeff_prime_shift h.zero (h.add _), hv, eval_above_depth,
    Polynomial.algebraMap_apply,
    Polynomial.coeff_C_of_ne_zero (mul_ne_zero hs (Fact.out : p.Prime).ne_zero)]

-- Project 11 · P.M62172 · lines 91–93 · adapted
-- The current reading edition uses the weak weight space; the original is strict.
theorem exists_bounded_operator_representation {K : Type} [Field K] [Infinite K]
    (N : ℝ) :
    ∃ t : WittMultiIndex dep →₀ Module.End K (weightAtMost p dep K 1 N),
      WittOperatorRepresentation p K t ∧
      (∀ I Q, (t I Q : WittCoordinatePolynomial K dep) = wittDerivative p K I Q) ∧
      ∀ (y : WittFamily p ι K) Q,
        (operatorValue p K (E := Module.End K (weightAtMost p dep K 1 N)) t y Q :
          WittCoordinatePolynomial K dep) = LocalEstimate.translateWitt dep K y Q := by
  exact ⟨boundedDerivativeOperators p dep K N, bounded_operator_representation N,
    boundedDerivative_apply, boundedOperatorValue_apply⟩

-- Project 11 · P.M62172 · w482457 · adapted
-- Restrict the test polynomial to a finite weight space, then forget the restriction.
theorem witt_derivative_prime_shift {K : Type} [Field K] [Infinite K] [CharP K p]
    (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    wittDerivative p K (single (⟨(l, i), Nat.lt_of_succ_lt hi⟩ : WittCoordIdx dep) s) ^ p =
      wittDerivative p K (single (⟨(l, i + 1), hi⟩ : WittCoordIdx dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := exists_bounded_weight (p := p) Q
  obtain ⟨A, _, _, f, T, _, hT, hcoeff, _⟩ :=
    (bounded_operator_representation (p := p) (K := K) (dep := dep) N).exists_multiplicative_polynomial
  have hp : (p : A) = 0 := by
    rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hshift := congrArg f (multiplicative_witt_prime_shift hp hT l i s hi)
  rw [map_pow, hcoeff, hcoeff] at hshift
  exact (boundedDerivative_pow_apply _ p ⟨Q, hN⟩).symm.trans
    (by rw [hshift, boundedDerivative_apply])

-- Project 11 · P.M62172 · lines 106–117
theorem derivative_pow_mem_degree_span {K : Type} [Field K] [Infinite K]
    (I : WittMultiIndex dep) (k : ℕ) :
    wittDerivative p K I ^ k ∈ Submodule.span K
      {x | ∃ J : WittMultiIndex dep, slotDegree p J = k • slotDegree p I ∧
        x = wittDerivative p K J} := by
  induction k with
  | zero =>
    exact Submodule.subset_span ⟨0, by funext l; simp [slotDegree],
      by rw [pow_zero, derivative_zero]⟩
  | succ k ih =>
    rw [pow_succ]
    refine mul_mem_span_of_generators (s' := {wittDerivative p K I}) ?_ ih
      (Submodule.subset_span rfl)
    rintro _ ⟨J, hJ, rfl⟩ _ rfl
    rw [derivative_comp]
    refine Submodule.sum_mem _ fun L hL =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, ?_, rfl⟩)
    rw [succ_nsmul, ← hJ]
    simpa using hL

end RationalAbcReading.Elimination
