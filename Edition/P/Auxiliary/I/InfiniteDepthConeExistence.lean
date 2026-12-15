/- Reading edition
Bounds λ² by a multiple of log u for infinite-depth data within bounds and constructs a
limit cone with box estimates matching that data.
-/

module

public import P.Auxiliary.H.HeightFunctionalAndTruncationProperties
import P.Auxiliary.Z.ZeroHeightModelConstruction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

private theorem lam_sq_le_log {u : ℕ → ℕ} (h : (Place2.inf u).withinBounds R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.budget fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.budget fun i => Real.log (u i), ?_⟩
  filter_upwards [S.eventually_lam_sq_le_J_rpow, (GrowthScale.ExpBounded.tendsto_log_div h.2.1).1.eventually_const_lt (half_lt_self pos),
    GrowthScale.tendsto_scale_atTop.eventually_gt_atTop 0] with i hi hLogBound28 hIndexJ
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ hIndexJ] at hLogBound28
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [Place2.u] at hLogBound28
  linarith

theorem exists_inf_coneData (u : ℕ → ℕ) : ∃ v : S.CATZeroModel, (Place2.inf u).withinBounds R → v.BoxEstimates ∧
    LaurentAndBoxEstimates u v := by
  by_cases h : (Place2.inf u).withinBounds R
  · obtain ⟨P⟩ := S.d.coneLimitData_nonempty R.U R.hU u S.lam (S.tendsto_lambda_atTop.mono_left R.hU) (S.lam_sq_le_log h)
    obtain ⟨ι, hι, hIotaSpec, val⟩ := exists_centered_gram_embedding P
    exact ⟨zeroHeightModel P ι, fun _ => ⟨zeroHeightModel_boxEstimates hι hIotaSpec val, zeroHeightModel_superadditive hι val⟩⟩
  · let : CompleteCATZeroSpace PUnit := { exists_midpoint := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties2 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, busemannSlope := fun _ _ => 0 }, fun h' => absurd h' h⟩
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
