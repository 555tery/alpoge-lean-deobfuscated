/- Reading edition
Uses projective-plane incidence to bound the size of a homogeneous filtration intersection
from below for large n. The bound combines the ambient mass with linear and quadratic
moment corrections.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData
import P.PrimeCoordinates.P.ProjectivePlaneIncidenceDimensionBound

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem ProjectivePlaneFiltrationData.model_integral_pos (P : ProjectivePlaneFiltrationData p M) : ∀ᶠ n : ℕ in atTop,
    ((n + 2).choose 2 : ℕ) * M.mass2 - (n + 1) * (linearMomentDeficit P.c.z P.c.R + ∑ j, ∑ a, linearMomentDeficit (P.z j a) P.c.R) -
      p * (quadraticMomentDeficit P.c.z P.c.R + ∑ j, ∑ a, quadraticMomentDeficit (P.z j a) P.c.R) +
      (∑ j, quadraticMomentDeficit (P.parallelLineFiber j) ((p + 1) * P.c.R) + ∑ a, ∑ b,
          quadraticMomentDeficit (P.incidentLineFiber a b) ((p + 1) * P.c.R)) ≤
    FiniteRankModel.size2 (P.E n) := by
  let z : ProjectivePlane.ProjectiveLineIndex p → M.F := fun l => l.elim P.c.z fun x => P.z x.1 x.2
  have hz : ∀ l, IsIntegerStep (z l) P.c.R := fun l => by
    cases l with
    | none => exact P.c.int
    | some x => exact P.int x.1 x.2
  have star : ∀ j, (extendProjectiveFamily p fun t => z (ProjectivePlane.incidentLine (.inl j) t)) =
      parallelLineFamily P.c.z P.z j := fun j =>
    congrArg (extendProjectiveFamily p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  have off : ∀ a b, (extendProjectiveFamily p fun t => z (ProjectivePlane.incidentLine (.inr (a, b)) t)) =
      incidentLineFamily P.z a b := fun a b =>
    congrArg (extendProjectiveFamily p) (funext fun t => by induction t using OnePoint.rec <;> rfl)
  filter_upwards [ProjectivePlane.model_integral_pos hz] with n hn
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, iInf_option, iInf_prod, star, off] at hn
  exact hn
end AuxiliaryTheory.PrimeCoordinates
