/- Reading edition
Uses integer step bounds for the signed coordinate sum and a dimension recurrence to prove
an eventual quadratic upper bound for the size of the projective-plane filtration
intersection.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData
import P.PrimeCoordinates.P.PlaneDimensionBoundsByLineSlices

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.integerStep_H (P : ProjectivePlaneFiltrationData p M) (j : OnePoint (ZMod p)) :
    IsIntegerStep (P.H j) ((p + 1) * P.c.R) :=
  ProjectiveStarData.integerStep_H P j
theorem ProjectivePlaneFiltrationData.signed_coordinate_sum_integer_step (P : ProjectivePlaneFiltrationData p M) :
    IsIntegerStep P.signedCoordinateSum ((p ^ 2 + 3 * p + 1) * P.c.R) :=
  ((ProjectiveStarData.supportFiltration_eval_boundedBy P).box (P.c.boundedBy_dual.smul p)).mono (le_of_eq (by ring))
theorem ProjectivePlaneFiltrationData.dim_succ_le_dim_add_step_sum (P : ProjectivePlaneFiltrationData p M) (n :
    ℕ) : FiniteRankModel.size2 (P.E (n + 1)) ≤ FiniteRankModel.size2 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), FiniteRankModel.size2 (P.signedCoordinateSum.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (ProjectiveStarData.plane_dim_le_terminal_add_sum P (n + 1)).trans (add_le_add
      (ProjectiveStarData.terminal_dim_le_prev_plane_dim P) le_rfl)
theorem ProjectivePlaneFiltrationData.model_integral_le_pow (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n :
    ℕ in atTop, FiniteRankModel.size2 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * linearMomentDeficit P.signedCoordinateSum ((p ^ 2 + p + 1) * P.c.R) +
      quadraticMomentDeficit P.signedCoordinateSum ((p ^ 2 + p + 1) * P.c.R) := by
  have sum : ∀ n, FiniteRankModel.size2 (P.E n) ≤ ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1),
      FiniteRankModel.size2 (P.signedCoordinateSum.step ((p ^ 2 + p + 1) * P.c.R - i)) := fun n => by
    induction n with
    | zero => simpa [ProjectiveStarData.degree_zero_terminal_eq_bot,
        FiniteRankModel.dim_bot] using ProjectiveStarData.plane_dim_le_terminal_add_sum P 0
    | succ n ih => exact ((P.dim_succ_le_dim_add_step_sum n).trans (add_le_add ih le_rfl)).trans_eq (Finset.sum_range_succ _ _).symm
  filter_upwards [eventually_ge_atTop (2 * ((p ^ 2 + 3 * p + 1) * P.c.R))] with n hn
  exact (sum n).trans (LocalModels.ProjectiveStarData.triangular_sum_dim_le_moment_deficits
      P.signed_coordinate_sum_integer_step (s := 2 * p * P.c.R) (by push_cast; ring) hn)
end AuxiliaryTheory.PrimeCoordinates
