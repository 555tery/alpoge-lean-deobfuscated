/- Reading edition
Defines a cubic growth bound along an ultrafilter, proves normalized logarithmic errors
vanish, and identifies a limiting rational volume with the volume of a join.
-/

module

public import P.Auxiliary.U.UltraproductPlacesAndRenamingIsometries
public import P.Auxiliary.R.RiemannSumApproximationOfPairing
public import P.Auxiliary.U.UltrafilterStageRepresentatives
public import P.Auxiliary.S.StageRepresentativeLatticeOperations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

namespace UltrafilterScale
variable {σ : UltrafilterScale} {m m' : ℕ → ℕ}
def CubicGrowthBound (σ : UltrafilterScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem eventually_one_le_scale (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J :=
    σ.first_supplement_of_conjugation.eventually_ge_atTop 1

theorem CubicGrowthBound.mono (h : σ.CubicGrowthBound m) (le : ∀ J, m' J ≤ m J) : σ.CubicGrowthBound m' :=
  h.imp fun _ hc => hc.mono fun J hIndexJ => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hIndexJ

theorem CubicGrowthBound.add (h : σ.CubicGrowthBound m) (h' : σ.CubicGrowthBound m') : σ.CubicGrowthBound fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem CubicGrowthBound.const_mul2 (h : σ.CubicGrowthBound m) (k : ℕ) : σ.CubicGrowthBound fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hIndexJ => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hIndexJ (by positivity)

theorem cubicGrowthBound_one (σ : UltrafilterScale) : σ.CubicGrowthBound fun _ => 1 :=
    ⟨1, σ.eventually_one_le_scale.mono fun J hIndexJ => by simpa using hIndexJ⟩

theorem CubicGrowthBound.tendsto_div_scale_of_sizeLogCost_bound (h : σ.CubicGrowthBound m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * sizeLogCost (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (StageRepresentative.tendsto_rank_error_div_zero h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.eventually_one_le_scale] with J hIndexJ hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem CubicGrowthBound.tendsto_rank_error_div_zero (h : σ.CubicGrowthBound m) : Tendsto (fun J =>
    sizeLogCost (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendsto_div_scale_of_sizeLogCost_bound (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (sizeLogCost_nonneg _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, sizeLogCost]
  · exact le_mul_of_one_le_left (sizeLogCost_nonneg _) (Nat.one_le_cast.2 e)

end UltrafilterScale

namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale} {l : StageRepresentative A σ} {S : ℕ → A.M.Sub Unit}

theorem shift_sub_le_iff_importedBelow {hS : ∀ J, A.Generated (S J)} {ϑ : ℝ} :
    shift2 ϑ (sub2 S hS) ≤ l ↔ ImportedBelow σ S (fun J => rationalExp (σ.u J) ϑ • 1) l.S l.t :=
  le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_left (S' := S) (t' := fun J => rationalExp (σ.u J) ϑ • 1) fun _ =>
      Fintype.equivFin Unit)

variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)
theorem tendsto_rationalVolume_join_shift (h : l.BoundedBelowByShift) (hS : ∀ J, A.Generated (S J)) (φ : ℝ) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (l.S J) (S J)) (Matrix.fromCols (l.t J) (rationalExp (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toMeasuredLattice.volume3 (R.U l ⊔ R.C.scale2 (-φ) (R.U (sub2 S hS))))) := by
  have lim := ((h.mono (le_join_left l (shift2 φ (sub2 S hS)))).U R).2.2
  rw [realize_join, show R.U (shift2 φ (sub2 S hS)) = _ from R.shift4 φ _] at lim
  refine lim.congr fun J => ?_
  rw [append2, height_mk]
  congr 1
  refine height_reindex_eq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (generated_direct_sum (l.word J) (hS J))
    (fun x => and_congr Iff.rfl mem_reindex) ?_
  rintro k (i | i) <;> rfl

end StageRepresentative
end AuxiliaryTheory
