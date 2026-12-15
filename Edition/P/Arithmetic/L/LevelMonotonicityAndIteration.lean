/- Reading edition
Proves that level bounds persist under increased tolerances and derives a quantitative
functional bound by iterating the single-step lifting estimate.
-/

import P.Arithmetic.B.BoundedFiberReductionStatements
import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

open scoped NNReal BigOperators
namespace ArithmeticCore.E.HasBoundedFibers.isWindowWeight.Top
open ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.HasBoundedFibers AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

theorem level_index_mono_reduction : AuxiliaryLimitReduction := by
  intro _ _ A d n S I y e m e' m' h he hm
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans hm, fun P hP hPExtra => ?_⟩
  obtain ⟨Γ, E, w, hi, hf, hd⟩ := hq P hP hPExtra
  exact ⟨Γ, E, w, hi, hf, hd.trans he⟩

theorem functional_bound_of_level_step : LevelStepConsequenceReduction := by
  intro _ _ _ hExistsShift A d n S I Φ a a' μ hΦ ha ha' hμ hAux j
  have c0 : 0 ≤ S.c₀ := S.hA.nonneg
  have hWidthTermNonneg : 0 ≤ S.c₀ * (S.depth5 : ℝ) ^ 2 := mul_nonneg c0 (sq_nonneg _)
  have hSqrtTermNonneg : 0 ≤ S.translateWitt := Real.sqrt_nonneg _
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt 2 := by nlinarith
  have hSqrtTwoLe : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  induction j with
  | zero =>
    intro y ρ D e m compatibility_of_successive_data ly hD hρ hSpan25 _ _ _
    have hD0 := d.D_nonneg compatibility_of_successive_data
    simp only [pow_zero, one_mul] at hρ hSpan25
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hρ, by linarith⟩
    have h1 := hΦ.le y low
    have hY := normOf_nonneg y.center2
    have h2 : 0 ≤ a' * norm2 y.center2 := mul_nonneg ha' hY
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    nlinarith
  | succ j ih =>
    intro y ρ D e m compatibility_of_successive_data ly hD hρ hSpan25 hsym he hm
    have hD0 := d.D_nonneg compatibility_of_successive_data
    have hRhoLeWidth : ρ ≤ S.depth5 := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have hDoubleRhoBound : 2 ^ j * (2 * ρ) ≤ S.depth5 := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hSpan25
    push_cast at hm ⊢
    have hjl : 0 ≤ (j : ℝ) * S.levelBounds3 := mul_nonneg (Nat.cast_nonneg j) hAux
    have hDAddWidthLe : D + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2 ≤ S.Db := by nlinarith
    have low : S.ActiveKeysBounded y := ⟨compatibility_of_successive_data, ly.mono hRhoLeWidth, by linarith⟩
    have hShiftCardLt : m + 2 * S.levelBounds3 < S.W.card := by linarith
    obtain ⟨g, hoff, hnorm, hShiftSpec⟩ := hExistsShift S I y e m low hsym he hShiftCardLt
    have fg : A.isFiniteBasic (g • y) := compatibility_of_successive_data.modularAction g
    have hShiftStepWidth : LocalModels.IsIntegerStep (g • y) S.depth5 := FiltrationApproximation.isIntegerStep_modularAction (ly.mono hRhoLeWidth) g
    have hShiftStepRho : LocalModels.IsIntegerStep (g • y) ρ := FiltrationApproximation.isIntegerStep_modularAction ly g
    have Dg : d.D (g • y) = d.D y := d.D_modularAction g compatibility_of_successive_data
    have hShiftAdmissible : S.ActiveKeysBounded (g • y) := ⟨fg, hShiftStepWidth, by rw [Dg]; exact low.2.2⟩
    have hb := hΦ.box y (g • y) low hShiftAdmissible
    have hi := hΦ.inv g y hoff low
    have hBoxAdmissible : A.isFiniteBasic (y ⊞₂ g • y) := compatibility_of_successive_data.box fg
    have hBoxStep : LocalModels.IsIntegerStep (y ⊞₂ g • y) (2 * ρ) := by rw [two_mul]; exact ly.box hShiftStepRho
    have hBoxEstimate := FiltrationApproximation.defect_sum_le_add_quadratic d c0 S.hA.box S.one_le compatibility_of_successive_data fg (ly.mono hRhoLeWidth) hShiftStepWidth
    have hBoxDLe : d.D (y ⊞₂ g • y) ≤ 2 * D + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2 := by linarith
    have hScaleBound25 : 2 ^ j * ((2 * D + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2) + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2) ≤
        S.Db := by linarith
    have hDoubleEAddSqrtNonneg : 0 ≤ 2 * e + S.translateWitt := by linarith
    have hIteratedCardLt : m + S.levelBounds3 + 2 * (j : ℝ) * S.levelBounds3 < S.W.card := by linarith
    have IH := ih (y ⊞₂ g • y) (2 * ρ) (2 * D + 2 * S.c₀ * (S.depth5 : ℝ) ^ 2) (2 * e + S.translateWitt)
        (m + S.levelBounds3)
      hBoxAdmissible hBoxStep hBoxDLe hDoubleRhoBound hScaleBound25 hShiftSpec hDoubleEAddSqrtNonneg hIteratedCardLt
    have hOneLeSqrtPow : 1 ≤ Real.sqrt 2 ^ j := one_le_pow₀ hs1
    have hSqrtPowNeZero : Real.sqrt 2 ^ j ≠ 0 := by positivity
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    have hT : a / Real.sqrt 2 ^ (j + 1) * Real.sqrt 2 = a / Real.sqrt 2 ^ j := by
      rw [pow_succ]; field_simp
    have hDivSqrtPowLe : a / Real.sqrt 2 ^ j ≤ a := div_le_self ha hOneLeSqrtPow
    have hDivSqrtPowNonneg : 0 ≤ a / Real.sqrt 2 ^ j := div_nonneg ha (by positivity)
    set t := a / Real.sqrt 2 ^ j with ht
    set T := a / Real.sqrt 2 ^ (j + 1) with hTDef
    set s := Real.sqrt 2 with hs
    set Y := norm2 y.center2 with hYDef
    set Z := norm2 (y ⊞₂ g • y).center2 with hZDef
    have hY : 0 ≤ Y := normOf_nonneg _
    have hDoubleTEq : 2 * T = t * s := by linear_combination s * hT - T * hsq
    have hA : 0 ≤ t + 2 * a' := by linarith
    have hc : 0 ≤ 4 * e + S.translateWitt := by linarith
    have hMulZLe : (t + 2 * a') * Z ≤ (t + 2 * a') * (s * Y + (4 * e + S.translateWitt)) :=
      mul_le_mul_of_nonneg_left hnorm hA
    have hDoubleTYEq : 2 * (T * Y) = t * (s * Y) := by linear_combination Y * hDoubleTEq
    have hScaledYLe : a' * (s * Y) ≤ a' * (3 / 2 * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSqrtTwoLe hY) ha'
    have hMulErrorLe : t * (4 * e + S.translateWitt) ≤ a * (4 * e + S.translateWitt) := mul_le_mul_of_nonneg_right hDivSqrtPowLe hc
    have hErrorProductNonneg : 0 ≤ (a + 2 * a') * (4 * e + 7 * S.translateWitt) := mul_nonneg (by linarith) (by linarith)
    have hOtherAMulYNonneg : 0 ≤ a' * Y := mul_nonneg ha' hY
    have hIteratedErrorNonneg : 0 ≤ (j : ℝ) * (a + 2 * a') * (e + S.translateWitt) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by linarith)
    nlinarith

end ArithmeticCore.E.HasBoundedFibers.isWindowWeight.Top
