/- Reading edition
Combines eventual degree-theory bounds to prove that the four-point abc bound holds for
all sufficiently large threshold parameters.
-/

module

public import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.T.ThreeBranchReductionAndLocalDefects

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem eventually_fourPointAbcBound : ∀ᶠ C in atTop, d.FourPointAbcBound C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.eventually_disjoint_prime_bound.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, hC2Spec, hC₂⟩ := (d.eventually_adjusted_section_bound.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, hC3Spec, hTower⟩ := d.degree_tower_le
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add wittAdditionPullback hR₀ hR₁
    fin range importedIteratedJumpAckermannBound off
  have h : FourPointHeights.FourPointHypotheses a b c E R₀ R₁ ν := ⟨ha, hab, add, wittAdditionPullback, hR₀,
      hR₁, fin, range, importedIteratedJumpAckermannBound, off⟩
  have degree2 := h.degree2
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have hTowerBound := hTower _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at hTowerBound
  have above := h.four_point_height_bound d star
  have below := h.le_ack_five_factorial_add d hTowerBound
  have sections := hC2Spec h.residue_zero_iff_exists_nsmul ν (2 * E.degree2) (by rw [h.threeBranch_totalRadius]; omega)
  simp only [FourPointHeights.FourPointHypotheses.residue_zero_iff_exists_nsmul, Fin.sum_univ_three,
      Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.adjustedDegree2 ν (h.residue_zero_iff_exists_nsmul.product_le_sections (2 * E.degree2)) at sections
  have m₁ := FourPointHeights.eventually_error_le_mul_scale (m := 2 * E.degree2 + 2 * R₁) (n := E.degree2) (by omega) (by nlinarith)
  have m₂ := FourPointHeights.eventually_error_le_mul_scale (m := 4 * R₀ + 3) (n := E.degree2) (by omega) (by nlinarith)
  have m₃ := FourPointHeights.eventually_error_le_mul_scale (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.degree2 +
      2 * R₁)) (n := E.degree2) (by omega) (by nlinarith)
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
  have hSqLeCube : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * sizeLogCost (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := sizeLogCost_nonneg (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left hSqLeCube hC₁
  have e₆ := mul_le_mul_of_nonneg_left hSqLeCube hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end DegreeTheory
end AuxiliaryTheory
