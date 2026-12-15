/- Reading edition
Defines a recursive degree bound with double-exponential growth, verifies its positivity
and upper estimate, and proves by induction an effective homogeneous ideal membership
theorem.
-/

import P.Arithmetic.W.WeightedMinorHeightReductions
import P.Arithmetic.Z.ZeroVariableHomogeneousIdealBound
import P.Arithmetic.C.ConstantGeneratorIdealBound
import P.Arithmetic.H.HomogeneousIdealDegreeMonotonicity
import P.Arithmetic.M.MatrixLinearSubstitutionProperties
import P.Arithmetic.R.ReductionToMonicHomogeneousGenerators
import P.Arithmetic.R.ResultantMembershipInGeneratedIdeal
import P.Arithmetic.S.SylvesterResultantHomogeneity
import P.Arithmetic.L.LiftingResultantZerosToCommonRoots
import P.Arithmetic.G.GridAvoidanceForLinearForms
import P.Arithmetic.H.HomogeneousMonicPolynomialDivision
import P.Arithmetic.M.MonicIdealBoundByElimination

namespace ArithmeticCore.WeightedCopyFamily

open MvPolynomial HasJacobianPowerIdentity

private def recursiveDegreeBound2 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | q + 1, m => recursiveDegreeBound2 q (m ^ 2) + m - 1

private theorem rec_degree_bound_pos : ∀ q m, 0 < m → 0 < recursiveDegreeBound2 q m
  | 0, _, _ => Nat.one_pos
  | q + 1, m, hm => by
    have := rec_degree_bound_pos q (m ^ 2) (pow_pos hm 2)
    simp only [recursiveDegreeBound2]
    omega

private theorem rec_degree_bound_le : ∀ q m, 0 < m → recursiveDegreeBound2 q m ≤ q * m ^ 2 ^ q + 1
  | 0, _, _ => by simp [recursiveDegreeBound2]
  | q + 1, m, hm => by
    have ih := rec_degree_bound_le q (m ^ 2) (pow_pos hm 2)
    have hPowBound8 : (m ^ 2) ^ 2 ^ q = m ^ 2 ^ (q + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    have hle : m ≤ m ^ 2 ^ (q + 1) := Nat.le_self_pow (pow_ne_zero _ two_ne_zero) m
    rw [hPowBound8] at ih
    simp only [recursiveDegreeBound2]
    rw [add_mul, one_mul]
    omega

private theorem homogeneous_span_at_rec_bound : ∀ q m, 0 < m → HomogeneousIdealBound q m (recursiveDegreeBound2 q m)
  | 0, m, _ => zero_variable_ideal_bound m
  | q + 1, m, hm =>
    ideal_bound_of_monic_case linear_substitution_properties q m _
      (monic_ideal_bound_induction_step homogeneous_ideal_degree_mono renamed_resultant_mem_span resultant_is_homogeneous exists_common_root_of_resultant_zero2 exceptional_tuple_density homogeneous_monic_division q m _ hm
        (rec_degree_bound_pos q (m ^ 2) (pow_pos hm 2)) (homogeneous_span_at_rec_bound q (m ^ 2) (pow_pos hm 2)))

theorem effective_nullstellensatz2 : EffectiveNullstellensatz := by
  intro q m ι K _ _ _ f hf hz g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases q with
    | zero => exact zero_variable_ideal_bound 0 ι K f hf hz g (by simpa [nullstellensatzDegreeBound] using hg)
    | succ q => exact degree_zero_generator_ideal_bound q _ ι K f hf hz g hg
  · exact homogeneous_ideal_degree_mono K q (recursiveDegreeBound2 q m) (nullstellensatzDegreeBound q m) _ (rec_degree_bound_le q m hm)
      (fun g' hg' => homogeneous_span_at_rec_bound q m hm ι K f hf hz g' hg') g hg

end ArithmeticCore.WeightedCopyFamily
