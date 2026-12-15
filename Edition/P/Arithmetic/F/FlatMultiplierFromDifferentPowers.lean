/- Reading edition
Combines the constant Taylor jet property of powers of different elements with fractional
ideal place bounds to establish flat multiplier existence.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements
import P.NumberFields.B.BalancedAlgebraicIntegerFactorizationPart2
import P.NumberFields.N.NumberFieldApproximationConstantBoundsPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory NumberField HeightElimination ArithmeticCore.NumberFields Module
open ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension.MainProof3 (house_le_of_forall_place_le4 log_house_le_log_of_house_le)

theorem flat_multiplier_reduction : FlatMultiplierReduction := by
  intro hRefinement hBE F _ _ n hn
  obtain ⟨hL, hMuUpper, hLogThree, -, -⟩ := ArithmeticCore.NumberFields.CoordDual.Data2.number_field_constant_bounds F
  unfold ArithmeticCore.NumberFields.CoordDual.Data2.logApproximationFactor ArithmeticCore.NumberFields.CoordDual.Data2.fieldComplexity at hLogThree
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have hDegreeBound : (finrank ℚ F : ℝ) * logRootDiscriminant F = Real.log |(discr F : ℝ)| := by
    unfold logRootDiscriminant; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (logRootDiscriminant F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, hDegreeBound, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨delta8, hIntegral12, hDeltaStep⟩ := hBE F I (fun _ => Real.exp (logRootDiscriminant F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hKey9, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hIntegral12
  have hμ : 0 < idealApproximationConstant F := by linarith
  have hDeltaNonneg : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (hDeltaStep (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < idealApproximationConstant F * Real.exp (logRootDiscriminant F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * idealApproximationConstant F * Real.exp (logRootDiscriminant F) with hBDef
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hL
    rw [hBDef]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : logHouse (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * idealApproximationConstant F) + logRootDiscriminant F) := by
    have h := log_house_le_log_of_house_le (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (house_le_of_forall_place_le4 (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, hBDef, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (hDeltaStep w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ hDeltaNonneg, fun x => hRefinement F n δ x hKey9, ?_, ?_⟩
  · unfold taylorJetHeightBound
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * idealApproximationConstant F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
      mul_le_mul_of_nonneg_left hLogThree (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * logRootDiscriminant F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold taylorJetHeightBound
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end ArithmeticCore.Flat
