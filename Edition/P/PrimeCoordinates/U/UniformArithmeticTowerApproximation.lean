/- Reading edition
Combines monotonicity of error and growth bounds with induction on tower levels to obtain
a uniform approximation exponent for all positive levels.
-/

module

public import P.PrimeCoordinates.C.CombinationSystemsAndFiberIdentity
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.PrimeCoordinates.I.IntervalModelTowerAssembly
import P.PrimeCoordinates.A.ArithmeticApproximationInductionSteps
import P.PrimeCoordinates.G.GradedApproximationInduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

private theorem eventually_error_and_power_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in scaleFilter,
    s.invLogPow a ≤ s.invLogPow a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_invPowers_pos_antitone, eventually_scale_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

private theorem HasBoundedInputLifts.mono {j a a' c c' : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) (ha :
    a' ≤ a) (hc : c ≤ c') : HasBoundedInputLifts d n C₀ j a' c' := by
  filter_upwards [h, eventually_error_and_power_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

private theorem HasUniformCoordinateApproximation.mono {j a c c' : ℕ} (h : HasUniformCoordinateApproximation d n C₀ j a c)
    (hc : c ≤ c') : HasUniformCoordinateApproximation d n C₀ j a c' := by
  filter_upwards [h, eventually_error_and_power_mono (le_refl a) hc] with s H m 𝒮
  obtain ⟨l, y, hy, hl⟩ := H 𝒮
  exact ⟨l, y, hy.mono le_rfl m.2, hl⟩

private theorem HasLinearBoxLiftBound.mono {C₁ : ℝ} {j a c c' : ℕ} (h : HasLinearBoxLiftBound d n C₀ C₁ j a c)
    (hc : c ≤ c') : HasLinearBoxLiftBound d n C₀ C₁ j a c' := by
  filter_upwards [h, eventually_error_and_power_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

private theorem exists_rat_approx_exponent_by_level (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) : ∀ j ≤ n, ∀ a,
    ∃ c, HasBoundedInputLifts d n C₀ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, rat_approx_zero hA h₀ a⟩
  | succ j ih =>
    intro hj a₅
    obtain ⟨a₄, h₅⟩ := rat_approx_succ_of_four_point hA h₀ hj a₅
    obtain ⟨a₃, h₄⟩ := four_point_of_aux_and_rat_approx hA h₀ hj a₄
    obtain ⟨a₂, h₃⟩ := aux_rat_approx_of_explicit_abc hA h₀ hj a₃
    obtain ⟨a₁, h₂⟩ := explicit_abc_of_rat_approx hA h₀ hj a₂
    obtain ⟨c, hc⟩ := ih (Nat.le_of_lt hj) (max a₁ a₃)
    obtain ⟨c₂, k₂⟩ := h₂ c
    obtain ⟨c₃, k₃⟩ := h₃ c₂
    obtain ⟨c₄, k₄⟩ := h₄ (max c c₃)
    obtain ⟨cFive, hCFive⟩ := h₅ c₄
    exact ⟨cFive, hCFive (k₄ ((k₃ (k₂ (hc.mono (le_max_left _ _) le_rfl))).mono (le_max_right _ _))
      (hc.mono (le_max_right _ _) (le_max_left _ _)))⟩

private theorem exists_approx_exponent_by_level (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∀ j ≤ n,
    ∀ a, ∃ c, HasLinearBoxLiftBound d n C₀ C₁ j a c := by
  intro j
  induction j with
  | zero => exact fun _ a => ⟨0, graded_approximation_zero hA h₀ C₁ a⟩
  | succ j ih =>
    intro hj a'
    obtain ⟨a, h⟩ := graded_approximation_succ hA h₀ C₁ hj a'
    obtain ⟨c₁, h₁⟩ := exists_rat_approx_exponent_by_level hA h₀ (j + 1) hj a
    obtain ⟨c₂, h₂⟩ := ih (Nat.le_of_lt hj) a
    obtain ⟨c, hc⟩ := h (max c₁ c₂)
    exact ⟨c, hc (h₁.mono le_rfl (le_max_left _ _)) (h₂.mono (le_max_right _ _))⟩

private theorem exists_uniform_tower_approx_exponent (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) : ∃ c : ℕ,
    ∀ᶠ s : Sc in scaleFilter, ∀ j : Fin n,
    ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J →
      HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (s.invLogPow 5) (s.residueRatio * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  choose c hc using fun j : Fin n => exists_approx_exponent_by_level hA h₀ C₁ (j + 1) j.2 5
  exact ⟨Finset.univ.sup c, eventually_all.2 fun j => (hc j).mono (Finset.le_sup (Finset.mem_univ j))⟩

end AuxiliaryTheory.PrimeCoordinates
