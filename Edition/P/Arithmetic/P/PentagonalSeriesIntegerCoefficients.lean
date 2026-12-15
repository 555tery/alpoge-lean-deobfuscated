/- Reading edition
Shows the pentagonal number power series has integer coefficients and uses them to verify
the stated expansion property of the Euler product, including the constant term.
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

namespace PentagonalExpansion

theorem pentagonal_coeff_cast (m : ℕ) :
    (PowerSeries.pentagonalSeries ℂ).coeff m =
      ((PowerSeries.pentagonalSeries ℤ).coeff m : ℂ) := by
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hm
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm,
      PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]

end PentagonalExpansion

theorem pentagonal_expansion : PentagonalExpansion := by
  refine ⟨fun m => (PowerSeries.pentagonalSeries ℤ).coeff m, ?_, fun q hq => ⟨?_, ?_⟩⟩
  · have h : pentagonal 0 = 0 := by simp [pentagonal_def]
    show (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1
    conv_lhs => rw [← h, PowerSeries.coeff_pentagonalSeries_pentagonal]
    simp
  · refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun m => ?_
    rw [← PentagonalExpansion.pentagonal_coeff_cast, norm_mul, norm_pow]
    refine mul_le_of_le_one_left (by positivity) ?_
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      simp [Int.coe_negOnePow]
    · simp [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm]
  · have h := hasSum_eulerFunction_pentagonalSeries hq
    rw [eulerFunction_eq_tprod hq] at h
    simpa only [PentagonalExpansion.pentagonal_coeff_cast] using h

end ArithmeticCore.ExtendedVars.RationalPlaces
