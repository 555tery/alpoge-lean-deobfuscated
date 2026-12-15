/- Reading edition
Specializes an auxiliary estimate to the empty prime set and uses logarithmic
nonnegativity to obtain a lower bound for section degrees.
-/

import P.AdditionalResults.P.PairedModuleImportsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open ArithmeticCore.NumberFields

namespace SectionDegreeLowerBound

theorem log_two_mul_height_radius_nonneg (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end SectionDegreeLowerBound

theorem section_degree_bound_of_empty_primes (indicatorWeight : Lengths.SectionDegreeWithDefectsLowerBound) : SectionDegreeLowerBound := by
  intro A k E e he hR
  have h := indicatorWeight A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := SectionDegreeLowerBound.log_two_mul_height_radius_nonneg E.H E.degree2 hR
  have hsq : 0 ≤ (E.degree2 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
