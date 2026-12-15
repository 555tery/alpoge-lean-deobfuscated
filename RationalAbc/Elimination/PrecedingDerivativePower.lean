import RationalAbc.Elimination.ConjugatedCoordinateOperator
import RationalAbc.Elimination.WittRepresentationPrimeShift

/-! Original final declaration of P.M53441, dependent on the original strict prime shift. -/
open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K]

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
