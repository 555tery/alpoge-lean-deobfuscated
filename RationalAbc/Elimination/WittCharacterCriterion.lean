import RationalAbc.Elimination.WittCharacterCoefficients
import RationalAbc.Certificates.Derivative

/-!
# A coefficient criterion for multiplicative Witt polynomials

Project 11, P.M81871:31–44,46–51,81–88.
Original mathematics: Alpöge–Anonymous–Claude.

If every coefficient derivative of T is multiplication of T by the
corresponding coefficient, evaluation of T is multiplicative under
Witt addition over every coefficient algebra. The statement does not
require an infinite field or an argument using rational points.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {A : Type} [CommRing A]

-- Project 11 · P.M81871 · lines 46–51
omit [Fact p.Prime] in
theorem evalWitt_sum_coefficients {S : Type} [CommRing S] [Algebra A S]
    (z : WittFamily p ι S) (T : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : T.support ⊆ s) :
    evalWitt A dep z T =
      ∑ I ∈ s, algebraMap A S (T.coeff I) *
        evalWitt A dep z (monomial I 1) := by
  classical
  have hT : T = ∑ I ∈ s, monomial I (T.coeff I) := by
    conv_lhs => rw [T.as_sum]
    exact Finset.sum_subset hs fun I _ hI => by
      rw [MvPolynomial.notMem_support_iff.mp hI, map_zero]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  calc
    evalWitt A dep z (monomial I (T.coeff I)) =
        evalWitt A dep z (C (T.coeff I) * monomial I 1) := by
          rw [C_mul_monomial, mul_one]
    _ = _ := by rw [map_mul, evalWitt, aeval_C]

-- Project 11 · P.M81871 · lines 31–44 · adapted to coefficients in A
theorem derivative_coefficient_sum (I J : WittMultiIndex dep)
    (T : WittCoordinatePolynomial A dep)
    {s : Finset (WittMultiIndex dep)} (hs : T.support ⊆ s) :
    (wittDerivative p A J T).coeff I =
      ∑ L ∈ s, (wittDerivative p A J (monomial L 1)).coeff I * T.coeff L := by
  classical
  have hT : T = ∑ L ∈ s, T.coeff L • monomial L (1 : A) := by
    conv_lhs => rw [T.as_sum]
    rw [Finset.sum_subset hs (fun L _ hL => by
      rw [MvPolynomial.notMem_support_iff.mp hL, map_zero])]
    exact Finset.sum_congr rfl fun L _ => by
      rw [smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [hT]
  rw [map_sum, coeff_sum]
  exact Finset.sum_congr rfl fun L _ => by
    rw [map_smul, coeff_smul, smul_eq_mul, mul_comm]

-- Project 11 · P.M81871 · lines 81–88
theorem multiplicative_eval_of_derivative_eigen
    {S : Type} [CommRing S] [Algebra A S]
    {T : WittCoordinatePolynomial A dep}
    (h : ∀ I, wittDerivative p A I T = C (T.coeff I) * T)
    (x y : WittFamily p ι S) :
    evalWitt A dep (x + y) T =
      evalWitt A dep x T * evalWitt A dep y T := by
  classical
  let s := (expandAtSum p dep A T).support ∪ T.support
  rw [evalWitt_add x y T (s := s) Finset.subset_union_left,
    evalWitt_sum_coefficients y T (s := s) Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [h, map_mul, evalWitt, aeval_C]
  ring

theorem wittCharacter_of_derivative_eigen [Fintype ι] [DecidableEq ι]
    {T : WittCoordinatePolynomial A dep}
    (h0 : constantCoeff T = 1)
    (h : ∀ I, wittDerivative p A I T = C (T.coeff I) * T) :
    WittMultiplicativePolynomial p T :=
  ⟨h0, fun _ _ _ => multiplicative_eval_of_derivative_eigen h⟩

end RationalAbcReading.Elimination
