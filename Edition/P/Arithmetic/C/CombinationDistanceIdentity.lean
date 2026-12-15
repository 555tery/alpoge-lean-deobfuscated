/- Reading edition
Splits interpolation of a lifted level component plus independent data into two terms. The
squared distance between the first interpolant and k times the sampled component equals
the difference of squared window endpoints.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility AuxiliaryTheory.PrimeCoordinates.RowInterpolation MetricCone

theorem line_average_distance : InterpolationLineSplit := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have hUpUpEq : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_up j.le_succ hj' _
  have shift : PrimeShiftInvariant (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n)) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) := by
    refine PrimeShiftInvariant.smul (fun L₁ L₂ hL => ?_) _
    rw [← hUpUpEq]
    exact up_prime_shift_invariant hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, component2 (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n)) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) E₁ E₂
      (branchSpace p t) = x t := fun t => (shift.shiftedStep_at_integer_node hE t).trans (hx t).symm
  have hShiftedStepMulEq : component2 (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n)) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) E₁ E₂ =
      component2 (LevelFunction.mul (lowerScaleNN η l) (L.G (j + 1))) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up (j + 1)))
        (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← shiftedStep_up hj', ← hUpUpEq]
  have u := nondegenerate_pair_reduce hj' hj' hE
  have low : determinedBy (pair2 (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂)) (pair2 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (reduce2 p (j + 1) a.1, reduce2 p (j + 1) a.2)) e
  have ext := (nodeIndex_cast_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (lowerScaleNN η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [integer_interp_eq_fibre_interp (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      integer_interp_eq_fibre_interp fun v => label (c v), integer_interp_eq_fibre_interp ext, hShiftedStepMulEq]
    refine hq.fibreInterp_add_fixed h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hv => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, branchSpace p (c i) = v := by simpa [threeBranchMatrices] using hv
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (dyadicScale η) ≤ ((threeBranchMatrices p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.variance_le_two.2.2
      have hAuxBound := h.eta_lt_quarter
      have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_prime_projective_line hc, NNReal.coe_one, mul_one]
      linarith
    have hGPrimeBound := (hG'.lift_levelStep_bound h hG u (threeBranchMatrices p c) le_rfl hk' (branchSpace p s)).2.1
    have hScaledShiftedStepEq : (fun v => (lo η l).toNNReal • component2 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) v) =
        component2 (LevelFunction.mul (lowerScaleNN η l) (L.G (j + 1))) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up (j + 1)))
          (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := funext fun v => by
      simp only [component2, tsub_self, MetricCone.zero_smul2, zero_box, one_smul, smul_box, lowerScaleNN]
    rw [integer_interp_eq_fibre_interp fun v => label (c v), ← label s, hShiftedStepMulEq, ← hScaledShiftedStepEq]
    rw [card_prime_projective_line hc] at hGPrimeBound
    exact hGPrimeBound

end ArithmeticCore.E.PreliminaryApproximation
