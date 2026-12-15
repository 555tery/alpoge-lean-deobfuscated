/- Reading edition
Derives node evaluation, valuation pairing lower and four point abc bounds from section,
disjoint prime and rational volume estimates, then instantiates each with explicit
constants.
-/

import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
import P.Auxiliary.E.EventuallyNodeEvaluationBound
import P.Auxiliary.P.PrimeDefectBoundsForSupportFibers
import P.Auxiliary.E.EventuallyValuationPairingLowerBound
import P.Auxiliary.L.LocalHeightBoundsFromTruncatedPairings
import P.Auxiliary.G.GlobalBoundsForZeroEvaluationDefects
import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.E.EventuallyFourPointAbcBound
import P.Auxiliary.T.ThreeBranchReductionAndLocalDefects
import P.Auxiliary.R.RestrictedHeightEstimates
import P.Auxiliary.G.GeometricRowTowerDegreeBounds
import P.Abc.A.AbcComponentConstants
import P.Abc.A.AbcEvaluationConstants

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.Abc.ExplicitConstants
open AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open AuxiliaryTheory.DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)
theorem _root_.ArithBounds.Abc.ExplicitConstants.node_bound_of_section {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (indicatorWeight :
    d.SectionDegreeAndDefectBound C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.NodeEvaluationBound C := by
  intro k E p hp
  exact ⟨ArithmeticModel.finite_basic_h_fiber_of_ne_zero E.toData2 E.fin (PrimeDefects2.cast_coprime_pair_ne_zero ℚ hp),
      PrimeDefects2.fiber_degree_and_reduction_error_bound d E h₀ indicatorWeight hC hp⟩


theorem _root_.ArithBounds.Abc.ExplicitConstants.node_bound_holds {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.NodeEvaluationBound C :=
  ArithBounds.Abc.ExplicitConstants.node_bound_of_section d (h₀ := by norm_num)
      (indicatorWeight := ArithBounds.Abc.ExplicitConstants.section_defect_bound_holds d
      (le_refl (90 : ℝ))) hC


theorem _root_.ArithBounds.Abc.ExplicitConstants.valuation_pairing_of_section {C₀ C : ℝ} (hC₀ :
    d.SectionDegreeAndDefectBound C₀)
    (hC : C₀ + 96 ≤ C) : d.ValuationPairingLowerBound C := by
  intro k E h₀
  exact ⟨EvaluationDefects.totalLocalDefect E, EvaluationDefects.total_local_defect_nonneg E,
      EvaluationDefects.sum_defect_log_le_global_bound d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => EvaluationDefects.generic_fiber_pairing_lower_bound d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.ArithBounds.Abc.ExplicitConstants.valuation_pairing_holds {C : ℝ} (hC : 90 + 96 ≤
    C) : d.ValuationPairingLowerBound C :=
  ArithBounds.Abc.ExplicitConstants.valuation_pairing_of_section d (hC₀ :=
      ArithBounds.Abc.ExplicitConstants.section_defect_bound_holds d
      (le_refl (90 : ℝ))) hC


theorem _root_.ArithBounds.Abc.ExplicitConstants.four_point_of_components {C₁ C₂ C₃ C : ℝ} (star :
    d.DisjointPrimeEvaluationBound C₁)
    (hC₁ : 0 ≤ C₁) (indicatorWeight : d.AdjustedSectionDegreeBound C₂) (hC₂ : 0 ≤ C₂) (hCThreeNonneg : 0 ≤ C₃)
    (hTower : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.isFiniteBasic z → LocalModels.IsIntegerStep z R → 1 ≤ |x| →
      d.rationalVolume (ArithmeticModel.stepTensor z R) (laurentEvaluation x R) ≤ z.mean2 * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.FourPointAbcBound C := by
  intro a b c E R₀ R₁ ν ha hab add hNu hR₀ hR₁
    fin range importedIteratedJumpAckermannBound off
  have h : FourPointHeights.FourPointHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, add, hNu, hR₀, hR₁, fin, range,
      importedIteratedJumpAckermannBound, off⟩
  have degree2 := h.degree2
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have hTowerBound := hTower _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hTowerBound
  have above := h.four_point_height_bound d star
  have below := h.le_ack_five_factorial_add d hTowerBound
  have sections := indicatorWeight h.residue_zero_iff_exists_nsmul ν (2 * E.degree2) (by rw [h.threeBranch_totalRadius]; omega)
  simp only [FourPointHeights.FourPointHypotheses.residue_zero_iff_exists_nsmul, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.adjustedDegree2 ν (h.residue_zero_iff_exists_nsmul.product_le_sections (2 * E.degree2)) at sections
  have m₁ := FourPointHeights.eventually_error_le_mul_scale (m := 2 * E.degree2 + 2 * R₁) (n := E.degree2) (by omega) (by nlinarith)
  have m₂ := FourPointHeights.eventually_error_le_mul_scale (m := 4 * R₀ + 3) (n := E.degree2) (by omega) (by nlinarith)
  have m₃ := FourPointHeights.eventually_error_le_mul_scale (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.degree2 + 2 * R₁)) (n := E.degree2)
      (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.degree2 := by exact_mod_cast (by omega : R₀ ≤ E.degree2)
  have n₁ : (R₁ : ℝ) ≤ E.degree2 := by exact_mod_cast (by omega : R₁ ≤ E.degree2)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.degree2 : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have hNSqMulLLeCubeMulL : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * sizeLogCost (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := sizeLogCost_nonneg (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left hNSqMulLLeCubeMulL hC₁
  have e₆ := mul_le_mul_of_nonneg_left hNSqMulLLeCubeMulL hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith


theorem _root_.ArithBounds.Abc.ExplicitConstants.four_point_holds {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.FourPointAbcBound C :=
  ArithBounds.Abc.ExplicitConstants.four_point_of_components d (star :=
      ArithBounds.Abc.ExplicitConstants.disjoint_prime_bound_holds d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (indicatorWeight := ArithBounds.Abc.ExplicitConstants.adjusted_section_bound_holds d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (hCThreeNonneg := by norm_num)
    (hTower := fun _ _ _ hfin hz hx => DegreeEstimates2.degree_tower_le d hfin hz hx) hC

end DegreeTheory
end ArithBounds.Abc.ExplicitConstants
