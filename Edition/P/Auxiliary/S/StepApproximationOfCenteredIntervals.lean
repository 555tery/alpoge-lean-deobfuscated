/- Reading edition
Establishes continuity and homogeneity estimates for the base pairing and bounds the
distance from a centered interval representative to a scaled interior step.
-/

module

public import P.Auxiliary.C.CenteredMidpointRepresentatives
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.P.ProjectionDefectAndFlatness

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2 FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x originalWittFamily z : S.X} {y : ℕ → S.A.M.F} {T : S.SubmoduleSequence}

theorem basePairing_sub_le_dist_mul_norm (x x' z : S.X) : S.basePairing x z - S.basePairing x' z ≤ dist x x' *
    EffectiveMixedShimuraModelForm.norm2 z :=
  (S.exists_geometric_base_change.pairing_sub_le_dist_mul inf_u0_withinBounds_and_depth.1 x x' _).trans_eq
      (congrArg _ (S.exists_geometric_base_change.busemann _ z inf_u0_withinBounds_and_depth.1))

theorem basePairing_smul_left (t : ℝ≥0) (x z : S.X) : S.basePairing (t • x) z = t * S.basePairing x z :=
    S.exists_geometric_base_change.busemann_smul_shift _ t x _ inf_u0_withinBounds_and_depth.1

theorem tendsto_sequence {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (FiltrationApproximation.tendsto_div_lambda_of_bounded S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.eventually_one_le_lam.mono fun i hi => ?_)
  field_simp
  ring

theorem admissible_and_degree_bound_of_height (h : S.IsAdmissibleExtension y) {ϱ : ℝ} (hGammaLe10 : 0 < ϱ) (word : ∀ i,
    S.A.Generated (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.AdmissibleSubspaceSequence T ∧ -(ϱ * S.degree4 T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.eventually_one_le_lam, FiltrationApproximation.eventually_one_le_J R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.AdmissibleSubspaceSequence T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IsAdmissibleExtension.tendsto_height_and_nonneg h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hGammaLe10]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_normalized_degree.const_mul ϱ).neg (IsAdmissibleExtension.tendsto_height_and_nonneg h).1
    (quot.mono fun _ => And.right)⟩

theorem dist_centeredMid_step_le {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.DegreeCompatible (fun i =>
    centeredMid (a i) (k i) (y i)) originalWittFamily.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.AdmissibleSubspaceSequence fun i => (y i).step (j i)) :
    dist originalWittFamily (ϱ • S.valClosure fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.weightLevelSet fun i => (y i).step (a i)) - val (S.weightLevelSet fun i => (y i).step (a i + k i))) := by
  have bound := ((tendsto_sequence hk).mul ((S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero fun i => (y i).step (a i)).sub
    (S.latticeUltralimit.tendsto_val_of_dist_tendsto_zero fun i => (y i).step (a i + k i))).sqrt).add
    (FiltrationApproximation.tendsto_div_lambda_of_bounded S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendsto_centered_dist_smul hm tm.shiftedIndicator_represents ϱ) bound fun i => ?_
  rw [shiftedIndicator, truncation_translate (FiltrationApproximation.mass_eq_one S.A), ← truncation_smul,
      ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_centeredMid_indicator_le _ _ _ (FiltrationApproximation.mass_eq_one S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
