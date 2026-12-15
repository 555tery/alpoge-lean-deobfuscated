/- Reading edition
Finds an integral quotient whose remainder at each infinite place is bounded by the ideal
approximation constant times the divisor’s absolute value there.
-/

import P.NumberFields.W.WeightedFractionalIdealApproximation

namespace ArithmeticCore.NumberFields
open NumberField Module

theorem principal_ideal_approximation : boundedIntegralRemainder := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hVCondition, hVBound⟩ := fractional_ideal_approximation F I (fun w => w (u : F)) hI0 hN hnorm (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hVCondition
  refine ⟨c, fun w => ?_⟩
  have h := hVBound w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h

end ArithmeticCore.NumberFields
