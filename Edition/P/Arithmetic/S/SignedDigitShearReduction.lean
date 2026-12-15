/- Reading edition
Expresses the signed digit transformation as a simultaneous shear and verifies the
separation and weight comparisons needed for its application.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem survives_eq_map_shear (z : ι → ℤ) (F : IsPlaneNorm dep → IntegerObservable) :
    G.survives dep z F = map_mem2 (coordinateShear2 (fun β : SignedDigitExpansion dep => (β, false)) (fun β => (β, true)) fun β => z (G.SignedDigitExpansion.slot β)) F := by
  funext x ω
  rcases x with ⟨β, _ | _⟩
  · simp [G.survives, map_mem2, coordinateShear2]
  · simp [G.survives, map_mem2, coordinateShear2]

theorem separated_by_points_false_true : SeparatedByPoints (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

theorem weighted_congruence_of_le {n : ℕ} (s t : SignedDigitExpansion dep → ℝ≥0) (ξ : ℝ≥0) (β : SignedDigitExpansion dep) (hst : s β ≤ t β) (l : ℕ) :
    level2 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤ level2 (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold level2
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> (try simp_all) <;> exact mul_le_mul_of_nonneg_left hst ξ.2

theorem survives_bound_of_shear_bound : LatticeTransferReduction := by
  intro _ hBase A d n K ι _ _ dep F z s t ξ y e i m hst
  rw [survives_eq_map_shear]
  refine hBase K (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) (fun β => (β, true)) (fun β => z (G.SignedDigitExpansion.slot β)) F _ y e i m
    separated_by_points_false_true fun β => ?_
  rcases hst β with h | h
  · exact Or.inr (weighted_congruence_of_le s t ξ β h)
  · exact Or.inl h

end ArithmeticCore.E.InfiniteDepthScaling
