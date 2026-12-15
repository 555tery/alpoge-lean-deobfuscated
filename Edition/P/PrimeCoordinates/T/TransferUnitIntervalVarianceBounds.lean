/- Reading edition
Establishes the unit interval model eventually, bounds the square root of the dyadic scale
between 1/(2t) and 1/t, and bounds the scaled variance by λ.
-/

module
public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights
import P.Auxiliary.F.FiltrationTruncationGeometry
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.L.LevelStepRenamingAndVarianceBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
theorem _root_.ArithmeticCore.canTransfer.eventually_unitIntervalModel : ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter,
    UnitIntervalModel s.etaOfScale s.lam := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_le_log 3 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_lambda 0 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine joinShiftedUnit (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith
theorem _root_.ArithmeticCore.canTransfer.eventually_sqrt_variance_bounds : ∀ᶠ s :
    Sc in ArithmeticCore.canTransfer.scaleFilter, s.t⁻¹ / 2 ≤ √(dyadicScale s.etaOfScale) ∧
    √(dyadicScale s.etaOfScale) ≤ s.t⁻¹ := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_unitIntervalModel,
    ArithmeticCore.canTransfer.eventually_le_log 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.etaOfScale = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.variance_le_two⟩⟩
  have := h.hLowerLe
  rw [e] at this ⊢
  nlinarith
theorem _root_.ArithmeticCore.canTransfer.eventually_scaled_variance_bounds : ∀ᶠ s :
    Sc in ArithmeticCore.canTransfer.scaleFilter, 0 ≤ (1 + 3 / √s.t) * lo s.etaOfScale s.lam * dyadicScale s.etaOfScale ∧
    (1 + 3 / √s.t) * lo s.etaOfScale s.lam * dyadicScale s.etaOfScale ≤ s.lam := by
  filter_upwards [ArithmeticCore.canTransfer.eventually_unitIntervalModel,
    ArithmeticCore.canTransfer.eventually_le_log 1 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num)),
    ArithmeticCore.canTransfer.eventually_le_lambda 0 (ArithmeticCore.canTransfer.le_T_of_le_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.etaOfScale s.lam := by linarith [h.lamLower]
  have h₄ : 0 ≤ dyadicScale s.etaOfScale := by linarith [h.hLowerLe, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.etaOfScale s.lam * dyadicScale s.etaOfScale ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.variance_le_two, h.small]
    _ = s.lam := by ring
section interpolated
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants2 W n lam η)
end interpolated
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
