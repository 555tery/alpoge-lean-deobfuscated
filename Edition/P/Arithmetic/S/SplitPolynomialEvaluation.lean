/- Reading edition
Proves by polynomial induction that evaluating complementary variables after splitting the
polynomial agrees with simultaneous substitution in the original polynomial.
-/

module
public import P.Arithmetic.S.SplitPolynomialLiftExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
open MvPolynomial

namespace SplitEvaluationAgreement

variable {ι : Type} [DecidableEq ι]

theorem splitPolynomial_C (T : Finset ι) (a : ℤ) : splitOptionPolynomial T (C a) = C (C a) := by
  simp [splitOptionPolynomial]

theorem splitPolynomial_add (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    splitOptionPolynomial T (p + q) = splitOptionPolynomial T p + splitOptionPolynomial T q := by
  simp [splitOptionPolynomial]

theorem splitPolynomial_mul (T : Finset ι) (p q : MvPolynomial (Option ι) ℤ) :
    splitOptionPolynomial T (p * q) = splitOptionPolynomial T p * splitOptionPolynomial T q := by
  simp [splitOptionPolynomial]

end SplitEvaluationAgreement

open SplitEvaluationAgreement in
theorem eval_split_polynomial : SplitEvaluationAgreement := by
  intro ι _ T ρ h W
  induction W using MvPolynomial.induction_on with
  | C a => rw [splitPolynomial_C]; simp
  | add p q hp hq => simp only [splitPolynomial_add, map_add, hp, hq]
  | mul_X p n hp =>
    rw [splitPolynomial_mul, map_mul, map_mul, hp, map_mul]
    congr 1
    rcases n with _ | i
    · simp [splitOptionPolynomial, splitOptionIndex]
    · by_cases hi : i ∈ T
      · simp [splitOptionPolynomial, splitOptionIndex, hi]
      · simp [splitOptionPolynomial, splitOptionIndex, hi]

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Size2
