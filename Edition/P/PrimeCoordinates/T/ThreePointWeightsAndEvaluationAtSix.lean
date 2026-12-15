/- Reading edition
Computes constant-weight interpolation parameters in two ranges, bounds the three-point
weight outside specified intervals, and restricts the image of six to six or two.
-/

module

public import P.PrimeCoordinates.L.LimitDensitiesOfFrobeniusExpansions
public import P.PrimeCoordinates.P.PairScoreMobiusInvariance
import P.PrimeCoordinates.C.ConstantWeightAsymptoticScores

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section R
variable {p : ℕ} [Fact p.Prime]
theorem projective_pair_eval_six_eq_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < diagonalPairScore (fun _ => a) (zeroTwoThreePoints p) f g) :
    projectivePairEval f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ projectivePairEval f g ((6 : ZMod p) :
        OnePoint _) = (2 : ZMod p) :=
  ProjectivePairScores.projectivePairEval_six_eq_six_or_two hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem constant_weight_formula_le_one (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (uniformLimitDensity N ω : ℝ) = N.card * ω - 2 ∧ (0 < uniformLimitDensity N ω → squareInterp N ω = id) := by
  have hd := ProjectivePairScores.asymptoticScore_eq_of_weight_le_one N ω h₁ h₂
  refine ⟨hd, fun h => (ProjectivePairScores.score_and_eval_of_positive_formula N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem three_point_weight_formula_ge_one (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (uniformLimitDensity N ω : ℝ) = 4 - 3 * ω ∧ (0 < uniformLimitDensity N ω → squareInterp N ω = id) := by
  have hd := ProjectivePairScores.asymptoticScore_card_three_upper N ω h3 h₁ h₂
  refine ⟨hd, fun h => (ProjectivePairScores.score_and_eval_of_positive_formula N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < uniformLimitDensity N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem three_point_weight_bound_outside_gaps (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧
    3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * uniformLimitDensity N ω ≤ 3 * ω := by
  have := ProjectivePairScores.asymptoticScore_le_of_no_pow_window N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem three_point_map_six_eq_six_or_two (hp : 7 ≤ p) (h : 0 < uniformLimitDensity (zeroTwoThreePoints p) ω) :
    squareInterp (zeroTwoThreePoints p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      squareInterp (zeroTwoThreePoints p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, hDecompositionSpec⟩ := ProjectivePairScores.exists_positive_pair_of_score_pos (zeroTwoThreePoints p) ω h
  exact hDecompositionSpec ▸ projective_pair_eval_six_eq_six_or_two hp ha hfg hpos
end R

end AuxiliaryTheory.PrimeCoordinates
