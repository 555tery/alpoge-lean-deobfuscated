/- Reading edition
Assigns each first coordinate its slot weight times the growth sequence J and each second
coordinate the squared logarithmic scale.
-/

import P.Arithmetic.C.CoordinateDepthBelowGlobalBound
import P.CoordinateModels.W.WittShearsAndWeightedFiltrations

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2 (tendsto_log_size_div_scale tendsto_const_log_size_div_scale
    eventually_scaled_size_le_exp log_squared_admissible_budget_zero
  mul_scale_admissible_budget
  pair_smul_independence_error small_const_smul_of_log_squared_box)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def pairedGrowthScales (R : GrowthScale) (τ : ι → ℝ≥0) : IsPlaneNorm dep → ℕ → ℝ
  | (β, false) => fun i => τ (SignedDigitExpansion.slot β) * R.J i
  | (_, true) => R.logSquaredScale

variable {dep} {R : GrowthScale} {τ : ι → ℝ≥0} {Z : IsPlaneNorm dep → IntegerProcess} {y : ι → IntegerSequence}

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.JointBoxLaw Z (pairedGrowthScales dep R τ))
  (hy : HasLogBudgetBelow R τ y)
include hn hd hτ h

end ArithmeticCore.G
