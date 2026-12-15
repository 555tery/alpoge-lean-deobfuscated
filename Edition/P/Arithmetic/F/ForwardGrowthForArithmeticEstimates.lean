/- Reading edition
Uses explicit polynomial growth inequalities to combine bounds for nonsingular modular
lifting, multipoint Witt vanishing, and unit adjustment after a forward step.
-/

import P.Arithmetic.P.ProjectiveHeightEstimateAssembly
import P.Vojta.W.WittInputsAndLatticeCore
import P.NumberFields.T.TwoSidedFractionalIdealPlaceBounds
import P.NumberFields.W.WeightedFractionalIdealApproximation
import P.NumberFields.P.PrincipalIdealRemainderBound
import P.NumberFields.T.TraceDualDenominatorFromDifferent
import P.NumberFields.P.PairedDenominatorsFromPlaceBounds
import P.NumberFields.D.DominatingCombinationFromApproximation
import P.NumberFields.I.IntegralChartClearingFromIdealBounds
import P.Arithmetic.T.TorsionCoordinateLatticeConstruction
import P.Arithmetic.M.MultipointWittVanishingProof
import P.Arithmetic.R.ResidueUnitAdjustmentEstimates
import P.Arithmetic.Q.QuarticDegreeIterateBounds
import P.Arithmetic.Q.QuarticHeightConstantBoundsProof

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2

namespace PolynomialGrowthBound

theorem mul_pow_le_hundredth_power {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem hundredth_power_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (hs : ForwardStep a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, hBound⟩, hRest⟩ := hs
  have hIdLe : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := hBound x
    unfold baseGrowth at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := hBound b
    unfold baseGrowth at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le hIdLe 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := hRest b

theorem sixteen_mul_fourth_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (hs : ForwardStep a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := mul_pow_le_hundredth_power (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := hundredth_power_le_next_growth hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem hundred_mul_fourth_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (hs : ForwardStep a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (mul_pow_le_hundredth_power (j := 7) (by omega) (by norm_num) (by norm_num)).trans (hundredth_power_le_next_growth hs b)

theorem twenty_mul_succ_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (hs : ForwardStep a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := mul_pow_le_hundredth_power (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := hundredth_power_le_next_growth hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end PolynomialGrowthBound

open PolynomialGrowthBound ExtendedVars.Arithmetic7 ExtendedVars.Arithmetic7.ProductChainReduction ExtendedVars.Arithmetic7.ResidueAdjustmentReduction in
theorem assemble_polynomial_growth_bound : PolynomialGrowthBound := by
  have short := torsion_coordinates_of_lattice_bounds (different_denominator_holds small_ideal_element_of_approximation) principal_ideal_approximation
  have hBound2 := witt_vanishing_holds V.witt_polynomial_inputs_hold
  have merge := residue_to_unit_adjustment (scaled_pair_holds small_ideal_element_of_approximation) (dominating_combination_holds fractional_ideal_approximation)
    (chart_clearing_holds fractional_ideal_approximation small_ideal_element_of_approximation)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast twenty_mul_succ_le_next_growth hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (product_bound_le_fourth_power N k a' a'' κ E _ (by omega)).trans (sixteen_mul_fourth_le_next_growth hs _),
      fun Γ k' hk' => hBound2 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (cube_bound_le_fourth_power N k a' a'' κ E Γ _ (by omega)).trans ((sixteen_mul_fourth_le_next_growth hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨unitAdjustmentConstant ζ φ A C, (adjustmentConstant_le ζ φ A g C hcard hC).trans (hundred_mul_fourth_le_next_growth hs g),
      merge ζ φ A C⟩

end ArithmeticCore.UniformExplicitBoundsForm
