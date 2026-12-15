import RationalAbc.Elimination.UnivariateCoordinate
import RationalAbc.Elimination.SaturatedIterateDeterminant
import RationalAbc.Elimination.FirstDerivativeOriginal
import RationalAbc.Elimination.BoundedPrimeShift

/-!
# Conjugated first Witt derivatives in one coordinate

Project 11, P.M53441. Original mathematics: Alpöge–Anonymous–Claude.
All thirteen declarations follow the original proof sequence and
hypotheses. The previously translated coefficient maps, polynomial
operator structure, triangular first derivatives and bounded operator
prime shift are imported rather than redefined.
-/

noncomputable section
namespace RationalAbcReading.Elimination
open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : WittCoordIdx dep}

-- Project 11 · P.M53441 · line 15 · w240751
theorem first_derivative_mul_commuted (x : WittCoordIdx dep) (Q R : WittCoordinatePolynomial K dep) :
    wittDerivative p K (Finsupp.single x 1) (Q * R) = Q * wittDerivative p K (Finsupp.single x 1) R + R * wittDerivative p K (Finsupp.single x 1) Q := by
  rw [first_derivative_partial_sum x (Q * R), first_derivative_partial_sum x Q, first_derivative_partial_sum x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
-- Project 11 · P.M53441 · line 24 · w063160
theorem first_derivative_variable_mem_complement (hy : y.1.2 + 1 = dep y.1.1) (x u : WittCoordIdx dep) :
    wittDerivative p K (Finsupp.single x 1) (X u) ∈ coordinateComplement K y := by
  refine supported_mono ?_ (first_derivative_variable x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

-- Project 11 · P.M53441 · line 32 · w931861
theorem first_derivative_mem_complement (hy : y.1.2 + 1 = dep y.1.1) (x : WittCoordIdx dep) {a : WittCoordinatePolynomial K dep} (ha : a ∈ coordinateComplement K y) :
    wittDerivative p K (Finsupp.single x 1) a ∈ coordinateComplement K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact first_derivative_variable_mem_complement hy x u
  | algebraMap c =>
    rw [first_derivative_partial_sum]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [first_derivative_mul_commuted]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

-- Project 11 · P.M53441 · line 42 · w140227
theorem first_derivative_top_eq_partial (hy : y.1.2 + 1 = dep y.1.1) (Q : WittCoordinatePolynomial K dep) : wittDerivative p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [first_derivative_partial_sum, Finset.sum_eq_single y, (first_derivative_variable y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(first_derivative_variable y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
-- Project 11 · P.M53441 · line 55 · conj
def conjugateCoordinateOperator (E : Module.End K (WittCoordinatePolynomial K dep)) : Polynomial (coordinateComplement K y) →+ Polynomial (coordinateComplement K y) :=
  AddMonoidHom.mk' (fun f => isolateCoordinate K y (E (restoreCoordinate K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
-- Project 11 · P.M53441 · line 59 · v722547
theorem conjugateCoordinateOperator_apply (E : Module.End K (WittCoordinatePolynomial K dep)) (f : Polynomial (coordinateComplement K y)) :
    conjugateCoordinateOperator K y E f = isolateCoordinate K y (E (restoreCoordinate K y f)) := rfl

omit [Fintype ι] in
-- Project 11 · P.M53441 · line 63 · w656520
theorem conjugateCoordinateOperator_iterate (E : Module.End K (WittCoordinatePolynomial K dep)) (i : ℕ) (Q : WittCoordinatePolynomial K dep) :
    (conjugateCoordinateOperator K y E)^[i] (isolateCoordinate K y Q) = isolateCoordinate K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conjugateCoordinateOperator_apply, restore_isolateCoordinate, pow_succ', Module.End.mul_apply]

-- Project 11 · P.M53441 · line 69 · w156745
theorem conjugate_first_derivative (hy : y.1.2 + 1 = dep y.1.1) (x : WittCoordIdx dep) : PolynomialDerivationPreservesDegree (conjugateCoordinateOperator K y (wittDerivative p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conjugateCoordinateOperator_apply, conjugateCoordinateOperator_apply, conjugateCoordinateOperator_apply, map_mul, first_derivative_mul_commuted, map_add, map_mul, map_mul, isolate_restoreCoordinate, isolate_restoreCoordinate]
  const a := ⟨⟨_, first_derivative_mem_complement hy x a.2⟩, by rw [conjugateCoordinateOperator_apply, restoreCoordinate_C]; exact isolateCoordinate_complement ⟨_, first_derivative_mem_complement hy x a.2⟩⟩
  var := ⟨⟨_, first_derivative_variable_mem_complement hy x y⟩, by rw [conjugateCoordinateOperator_apply, restoreCoordinate_X]; exact isolateCoordinate_complement ⟨_, first_derivative_variable_mem_complement hy x y⟩⟩

-- Project 11 · P.M53441 · line 75 · w627884
theorem derivative_pow_exactWeight_general {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep} (h : Q ∈ exactWeight p dep K ω γ) (I : WittMultiIndex dep) (i : ℕ) :
    (wittDerivative p K I ^ i) Q ∈ exactWeight p dep K ω (γ - i * indexWeight p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_exactWeight I ih

omit [Fintype ι] [DecidableEq ι] in
-- Project 11 · P.M53441 · line 84 · w857396
theorem top_coordWeight_eq_one (hy : y.1.2 + 1 = dep y.1.1) : coordWeight p y = 1 := by
  rw [coordWeight, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

-- Project 11 · P.M53441 · line 87 · w148246
theorem indexWeight_eq_nsmul_slotDegree {ω : ι → ℝ} {I J : WittMultiIndex dep} {k : ℕ} (h : slotDegree p J = k • slotDegree p I) :
    indexWeight p ω J = k * indexWeight p ω I := by
  rw [indexWeight_eq_sum, indexWeight_eq_sum, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

-- Project 11 · P.M53441 · line 97 · w796004
theorem derivative_pow_mem_ideal_of_slot_span (I : WittMultiIndex dep) (i : ℕ) {c : ℝ} (h : i * indexWeight p 1 I ≤ c) (Q : WittCoordinatePolynomial K dep) :
    (wittDerivative p K I ^ i) Q ∈ Ideal.span {x | ∃ J : WittMultiIndex dep, indexWeight p 1 J ≤ c ∧ x = wittDerivative p K J Q} := by
  have hE := derivative_pow_mem_degree_span (p := p) (K := K) I i
  generalize wittDerivative p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, hdegree, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (indexWeight_eq_nsmul_slotDegree hdegree).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE ihE => exact add_mem hE ihE
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

-- Project 11 · P.M53441 · line 111 · v263823
theorem exists_preceding_derivative_power [CharP K p] {y : WittCoordIdx dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : WittCoordIdx dep, coordWeight p x * p = 1 ∧ ∀ Q : WittCoordinatePolynomial K dep, (wittDerivative p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [witt_derivative_prime_shift l j 1 hj]
    exact first_derivative_top_eq_partial hy Q

end RationalAbcReading.Elimination
