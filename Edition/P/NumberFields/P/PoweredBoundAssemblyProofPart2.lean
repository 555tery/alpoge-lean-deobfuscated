/- Reading edition
Shows that prime-weighted normalized valuations of norms are nonnegative and combines the
per-prime relative height bound with the log-norm formula to bound the global relative
height by log norm times the lattice relation.
-/

import P.NumberFields.R.RelativeHeightAndJoinDefectEstimatesPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
open AuxiliaryTheory NumberField ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates
    ArithmeticCore.NumberFields.BoxEstimates

namespace PoweredBoundAssembly

theorem log_mul_padicVal_norm_div_nonneg {F : Type} [Field F] [NumberField F] (ℓ : Nat.Primes) (a : 𝓞 F) :
    0 ≤ Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) :=
  mul_nonneg (Real.log_natCast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end PoweredBoundAssembly

open PoweredBoundAssembly in
theorem assemble_powered_bound : PoweredBoundAssembly := by
  intro le hStep A q a U U' ha
  have hsum := (hStep A.F q a ha).1
  have hrel : 0 ≤ ValuedLattice.rel U U' := ValuedLattice.rel_nonneg U U'
  refine ⟨?_, ?_⟩
  · unfold ArithmeticModel2.relativeHeightAwayFrom
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [hsum, Finset.sum_mul]
    unfold ArithmeticModel2.relativeHeightAwayFrom
    calc _ ≤ ∑ ℓ ∈ (EffectiveMixedShimuraModelForm.FinitePlace2.supportFunction (Algebra.norm ℤ a).natAbs).erase q,
            Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F) * ValuedLattice.rel U U' := by
          refine Finset.sum_le_sum fun ℓ _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (le A ℓ a U U' ha) (Real.log_natCast_nonneg _)
      _ ≤ _ := by
          convert Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q _)
            (fun ℓ _ _ => mul_nonneg (log_mul_padicVal_norm_div_nonneg ℓ a) hrel)

end ArithmeticCore.NumberFields.BoxEstimates.StrictMeasuredSystem
