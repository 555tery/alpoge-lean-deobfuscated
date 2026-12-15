/- Reading edition
Constructs renaming and centered truncation maps on the metric ultralimit and controls
representative heights under box addition, scaling, renaming, and truncation.
-/

module

public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnesses
public import P.Auxiliary.P.PrimeWindowFilterAndProductPacking
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone FiltrationApproximation
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
abbrev ambientCone := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ambientCone R S.lam S.A
abbrev IsAdmissibleExtension := AuxiliaryTheory.EffectiveMixedShimuraModelForm.IsAdmissibleExtension S.d R S.lam
abbrev DegreeCompatible := AuxiliaryTheory.EffectiveMixedShimuraModelForm.DegreeCompatible S.d R S.lam
abbrev boundedStepSet := AuxiliaryTheory.EffectiveMixedShimuraModelForm.boundedStepSet S.d R S.lam
abbrev ShiftChainCondition := AuxiliaryTheory.EffectiveMixedShimuraModelForm.ShiftChainCondition S.d R S.lam
abbrev infimalHeight := AuxiliaryTheory.EffectiveMixedShimuraModelForm.infimalHeight S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := exists_ultrafilter_limit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitz_renaming (g : ProjectiveVarieties2) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toEquivariantModel.isometry_actOn (g i)).lipschitzWith
theorem actOn_zero (g : ProjectiveVarieties2) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_zero, dist_self, mul_zero]⟩
def renameCone (g : ProjectiveVarieties2) : S.ambientCone → S.ambientCone := (MetricUltralimit.exists_hom_of_kernel_preserving (fun i y => g i • y) 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose
theorem lipschitz_truncate (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate2 (a * S.lam i)).center2 :=
  .of_dist_le_mul fun y z => (Filtration2.dist_truncation_le (mass_eq_one S.A) _ _).trans ((Filtration2.lipschitz_truncate _).dist_le_mul y z)
theorem centered_truncate_zero_bounded (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate2 (a * S.lam i)).center2) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [FiltrationApproximation.centered_truncate_zero_bounded, Filtration2.truncation_zero, dist_self, mul_zero]⟩
def truncateCone (a : ℝ≥0) : S.ambientCone → S.ambientCone :=
  (MetricUltralimit.exists_hom_of_kernel_preserving (fun i y => (y.truncate2 (a * S.lam i)).center2) 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose

private abbrev ScaledSequenceSpace := BoundedUltralimitFamily R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitz_renameCone (g : ProjectiveVarieties2) : LipschitzWith 1 (S.renameCone g) :=
  (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose_spec.1

private def ScaledSequenceSpace.map {S : FinitePlace2 R} (f : ℕ → S.A.M.F → S.A.M.F) (distBound2 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.ScaledSequenceSpace) : S.ScaledSequenceSpace :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (distBound2 i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def ScaledSequenceSpace.modularAction {S : FinitePlace2 R} (g : ProjectiveVarieties2) : S.ScaledSequenceSpace → S.ScaledSequenceSpace :=
  ScaledSequenceSpace.map (fun i y => g i • y) (S.lipschitz_renaming g) fun i => S.A.toEquivariantModel.actOn_zero (g i)
private def ScaledSequenceSpace.truncate2 {S : FinitePlace2 R} (a : ℝ≥0) : S.ScaledSequenceSpace → S.ScaledSequenceSpace :=
  ScaledSequenceSpace.map (fun i y => (y.truncate2 (a * S.lam i)).center2) (S.lipschitz_truncate a) fun i => by rw [FiltrationApproximation.centered_truncate_zero_bounded, Filtration2.truncation_zero]

private theorem renameCone_mk (g : ProjectiveVarieties2) (p : S.ScaledSequenceSpace) : S.renameCone g (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) :=
  (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_renaming g) (S.actOn_zero g)).choose_spec.2 p _ fun _ => rfl
private theorem truncateCone_mk (a : ℝ≥0) (p : S.ScaledSequenceSpace) : S.truncateCone a (MetricUltralimit.mk p) = MetricUltralimit.mk (p.truncate2 a) :=
  (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.ambientCone} {y y' : ℕ → S.A.M.F}
private theorem ScaledSequenceSpace.tendsto_dist_ultraproduct (p q : S.ScaledSequenceSpace) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (MetricUltralimit.mk p) (MetricUltralimit.mk q))) :=
  (MetricUltralimit.tendsto_dist_ultraproduct p q).congr fun i => abs_inv_lambda_mul S i _

private theorem ScaledSequenceSpace.rep (p : S.ScaledSequenceSpace) (h : S.IsAdmissibleExtension y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.DegreeCompatible y (MetricUltralimit.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.2 (e.congr fun i => (abs_inv_lambda_mul S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [abs_inv_lambda_mul] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem firstMoment_small_of_dist_small (h : (fun i => (y i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).mean2 - (y' i).mean2) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Filtration2.abs_degree_sub_le_dist (mass_eq_one S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (isLittleO_lambda_of_div_tendsto S e))

private theorem tendsto_dist_div_lam_zero_of_bounded {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendsto_div_lambda_of_bounded S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem IsAdmissibleExtension.height_isBigO_of_le_mul (h : S.IsAdmissibleExtension y) (fin : ∀ i, S.A.isFiniteBasic (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem DegreeCompatible.tendsto_dist_ultraproduct (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact ScaledSequenceSpace.tendsto_dist_ultraproduct ⟨y, b⟩ ⟨y', b'⟩
theorem DegreeCompatible.tendsto_scaled_inner (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    Tendsto (fun i => MetricCone.pairing2 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (MetricCone.pairing2 x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (MetricUltralimit.tendsto_scaled_inner ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem DegreeCompatible.tendsto_scaled_norm (h : S.DegreeCompatible y x) :
    Tendsto (fun i => MetricCone.norm2 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.norm2 x)) ∧
    Tendsto (fun i => MetricCone.norm2 (y i).center2 / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.norm2 x)) ∧
    Tendsto (fun i => dist (y i) (y i).center2 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).center2 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_centered_eq_abs_first_moment (mass_eq_one S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have hScaledNormTendsto : Tendsto (fun i => MetricCone.norm2 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (MetricCone.norm2 x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (MetricUltralimit.tendsto_scaled_norm ⟨y, b⟩).congr fun i => abs_inv_lambda_mul S i _
  refine ⟨hScaledNormTendsto, hScaledNormTendsto.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem IsAdmissibleExtension.tendsto_height_and_nonneg (h : S.IsAdmissibleExtension y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := eventually_bounded_div_lambda_sq_J S h.height
  have lim := tendsto_ultrafilterLimit_of_bounded R.U hC
  exact ⟨lim, ge_of_tendsto lim ((eventually_pos_lam_sq_mul_J S).mono fun i hi => div_nonneg (S.d.D_nonneg (h.fin i)) hi.le)⟩
theorem IsAdmissibleExtension.exists_measurable_rep (h : S.IsAdmissibleExtension y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), MetricCone.norm2 (y i) ≤ C * S.lam i) :
    ∃ x, S.DegreeCompatible y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, eventually_one_le_lam S] with i hi h₁
  rwa [abs_inv_lambda_mul, div_le_iff₀ (by linarith)]
theorem DegreeCompatible.of_uniform_approx (h : S.DegreeCompatible y x) (h' : S.IsAdmissibleExtension y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.DegreeCompatible y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact ScaledSequenceSpace.rep ⟨y, b⟩ h' e
theorem exists_admissible_eventually_eq (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IsAdmissibleExtension y' ∧ (∀ i, LocalModels.IsIntegerStep (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.topPath, LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _)⟩]
  have hEventuallyEq : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (hEventuallyEq.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (hEventuallyEq.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, hEventuallyEq⟩
private theorem IsAdmissibleExtension.height_le_mul_of_le (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendsto_height_and_nonneg.1 (h.tendsto_height_and_nonneg.1.const_mul t) ((eventually_pos_lam_sq_mul_J S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem zero_represents_zero : S.DegreeCompatible (fun _ => 0) 0 :=
  ⟨⟨fun _ => .topPath, ⟨fun _ => 0, fun _ => .topPath, const_isBigO_J_tenth R _⟩,
    by simpa only [Filtration2.first_moment_eq_zero2] using isLittleO_zero _ _,
    by simpa only [S.d.D_zero] using isBigO_zero _ _⟩, _, MetricUltralimit.zero_eq_mk2⟩
private theorem IsAdmissibleExtension.box (h : S.IsAdmissibleExtension y) (h' : S.IsAdmissibleExtension y') :
    S.IsAdmissibleExtension (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, component2, hρ⟩ := h.range
  obtain ⟨ρ', hCoordinateBounds, hRhoRange⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hRhoRange).add (const_isBigO_J_tenth R _)
  have hScaledGrowth := (sq_isLittleO_lambda_sq_mul_J S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    defect_sum_le_add_quadratic S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((component2 i).of_le2 (by omega))
      ((hCoordinateBounds i).of_le2 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.IsAdmissibleExtension fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (component2 i).box3 (hCoordinateBounds i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hRhoRange
    · simpa only [Filtration2.degree_box] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add hScaledGrowth.isBigO)
      exact (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendsto_height_and_nonneg.1.add h'.tendsto_height_and_nonneg.1).add hScaledGrowth.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendsto_height_and_nonneg.1 lim ((eventually_pos_lam_sq_mul_J S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem DegreeCompatible.box (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y' z) :
    S.DegreeCompatible (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hAdmissible21, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := MetricUltralimit.exists_box_representative (⟨y, b⟩ : S.ScaledSequenceSpace) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(IsAdmissibleExtension.box adm hAdmissible21).1, hw, sum⟩, (IsAdmissibleExtension.box adm hAdmissible21).2⟩
theorem DegreeCompatible.smul (h : S.DegreeCompatible y x) (t : ℝ≥0) : ∃ y', S.DegreeCompatible y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, LocalModels.IsIntegerStep (y i) ρ → LocalModels.IsIntegerStep (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD controlled_approx_of_same_point component2 using fun i => exists_finite_approx_smul S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_dist_div_lam_zero_of_bounded (.of_forall fun i => (dist_comm _ _).trans_le (controlled_approx_of_same_point i))
  have hAdmissible21 : S.IsAdmissibleExtension y' :=
    ⟨fin, ⟨_, fun i => component2 i _ (hy i), ceil_add_isBigO_J_tenth (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      firstMoment_small_of_dist_small (by simpa only [Filtration2.degree_smul] using adm.mean.const_mul_left t) e, IsAdmissibleExtension.height_isBigO_of_le_mul adm fin hD⟩
  exact ⟨y', ScaledSequenceSpace.rep (MetricUltralimit.smulRepresentative t ⟨y, b⟩) hAdmissible21 e, IsAdmissibleExtension.height_le_mul_of_le adm hAdmissible21 hD, controlled_approx_of_same_point, component2⟩
theorem DegreeCompatible.modularAction (h : S.DegreeCompatible y x) (g : ProjectiveVarieties2) :
    S.DegreeCompatible (fun i => g i • y i) (S.renameCone g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.D_modularAction (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).modularAction _, ⟨ρ, fun i => isIntegerStep_modularAction (hy i) _, hρ⟩, ?_, ?_⟩, _, S.renameCone_mk g ⟨y, b⟩⟩, ?_⟩
  · simpa only [EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem DegreeCompatible.truncate2 (h : S.DegreeCompatible y x) (a : ℝ≥0) : ∃ y', S.DegreeCompatible y' (S.truncateCone a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate2 (a * S.lam i)).center2) ≤ 3) ∧
    ∀ i, LocalModels.IsIntegerStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD controlled_approx_of_same_point component2 using fun i => exists_truncation_approx S.d (adm.fin i) (hy i) (a * S.lam i)
  have hCoordinateBounds : ∀ i, LocalModels.IsIntegerStep (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using component2 i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).truncate2 (a * S.lam i)).center2 (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_dist_div_lam_zero_of_bounded (.of_forall fun i => (dist_comm _ _).trans_le (controlled_approx_of_same_point i))
  have hAdmissible21 : S.IsAdmissibleExtension y' :=
    ⟨fin, ⟨_, hCoordinateBounds, ceil_add_isBigO_J_tenth (fun i => by positivity) ((lambda_isBigO_J_tenth S).const_mul_left _) 0⟩,
      firstMoment_small_of_dist_small (by simpa only [Filtration2.degree_truncation (mass_eq_one S.A)] using isLittleO_zero _ _) e,
      IsAdmissibleExtension.height_isBigO_of_le_mul adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ IsAdmissibleExtension.height_le_mul_of_le adm hAdmissible21 hD', fun i => (controlled_approx_of_same_point i).trans (by norm_num), hCoordinateBounds⟩
  rw [S.truncateCone_mk a ⟨y, b⟩]
  exact ScaledSequenceSpace.rep _ hAdmissible21 e

theorem boundedStepSet.pairModel_property {a} (h : x ∈ S.boundedStepSet a) : x ∈ S.ShiftChainCondition :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem boundedStepSet.mono {a a'} (h : x ∈ S.boundedStepSet a) (ha : a ≤ a') : x ∈ S.boundedStepSet a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.of_le2 (Nat.ceil_mono (by gcongr))⟩
theorem boundedStepSet.smul {a} (h : x ∈ S.boundedStepSet a) (t : ℝ≥0) : t • x ∈ S.boundedStepSet (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', hRep10, -, -, component2⟩ := DegreeCompatible.smul rep t
  obtain ⟨ρ, hy', -⟩ := hRep10.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).truncate2 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_dist_div_lam_zero_of_bounded (c := t + 2) (hy.mono fun i hi => ?_)
    have move := dist_truncate_le_abs_sub (mass_eq_one S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [truncate_eq_self (component2 i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (hRep10.1.fin i).truncate2 (n i)
  have hCoordinateBounds := fun i => integer_step_truncate_nat (hy' i) (n i)
  refine ⟨fun i => (y' i).truncate2 (n i), hRep10.of_uniform_approx ⟨fin, ⟨n, hCoordinateBounds, ?_⟩, firstMoment_small_of_dist_small hRep10.1.mean e, ?_⟩ e,
    .of_forall hCoordinateBounds⟩
  · exact ceil_add_isBigO_J_tenth (fun i => by positivity) ((lambda_isBigO_J_tenth S).const_mul_left _) 0
  · exact IsAdmissibleExtension.height_isBigO_of_le_mul hRep10.1 fin fun i => (S.d.D_truncate_le (hRep10.1.fin i) _).trans_eq (one_mul _).symm
private theorem boundedStepSet.box {a a'} (h : x ∈ S.boundedStepSet a) (h' : z ∈ S.boundedStepSet a') : x ⊞₂ z ∈ S.boundedStepSet (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', hRep10, hy'⟩ := h'
  refine ⟨_, (DegreeCompatible.box rep hRep10).1, ?_⟩
  filter_upwards [hy, hy', eventually_one_le_lam S] with i hi hi' h₁
  refine (hi.box3 hi').of_le2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem boundedStepSet.modularAction {a} (h : x ∈ S.boundedStepSet a) (g : ProjectiveVarieties2) : S.renameCone g x ∈ S.boundedStepSet a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (DegreeCompatible.modularAction rep g).1, hy.mono fun i hi => isIntegerStep_modularAction hi (g i)⟩
private theorem DegreeCompatible.truncate_mem_boundedStepSet (h : S.DegreeCompatible y x) (a : ℝ≥0) : S.truncateCone a x ∈ S.boundedStepSet (2 * a) := by
  obtain ⟨y', rep, -, -, component2⟩ := h.truncate2 a
  exact ⟨y', rep, .of_forall component2⟩
theorem DegreeCompatible.pairModel_property (h : S.DegreeCompatible y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate2 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.ShiftChainCondition := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.truncateCone a x, Set.mem_iUnion.2 ⟨_, h.truncate_mem_boundedStepSet a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendsto_scaled_norm.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.truncateCone_mk a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (ScaledSequenceSpace.tendsto_dist_ultraproduct _ _) bound ?_
  filter_upwards [ha, eventually_one_le_lam S] with i hi h₁
  have hDistTriangle := dist_triangle (y i) (y i).center2 ((y i).truncate2 (a * S.lam i)).center2
  have short := Filtration2.dist_truncation_le (mass_eq_one S.A) (y i) ((y i).truncate2 (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (hDistTriangle.trans (by linarith)) (Nat.cast_nonneg _)
private theorem mapsTo_cone_of_continuous {f : S.ambientCone → S.ambientCone} (hf : Continuous f) (rep : ∀ y x, S.DegreeCompatible y x → ∃ y', S.DegreeCompatible y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.boundedStepSet a, ∃ a', f x ∈ S.boundedStepSet a') : ∀ x ∈ S.ShiftChainCondition, f x ∈ S.ShiftChainCondition := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem zero_mem_cone : (0 : S.ambientCone) ∈ S.ShiftChainCondition :=
  boundedStepSet.pairModel_property (a := 0) ⟨_, zero_represents_zero, .of_forall fun _ => LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _)⟩
theorem smul_mem_cone (t : ℝ≥0) : ∀ x ∈ S.ShiftChainCondition, t • x ∈ S.ShiftChainCondition :=
  mapsTo_cone_of_continuous (LipschitzWith.of_dist_le_mul fun x z => (MetricCone.dist_smul_smul t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, boundedStepSet.smul h t⟩
theorem box_mem_cone : ∀ x ∈ S.ShiftChainCondition, ∀ z ∈ S.ShiftChainCondition, x ⊞₂ z ∈ S.ShiftChainCondition := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (DegreeCompatible.box hy hy').1⟩, map_mem_closure₂ continuous_box hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, boundedStepSet.box ha ha'⟩
theorem rename_mem_cone (g : ProjectiveVarieties2) : ∀ x ∈ S.ShiftChainCondition, S.renameCone g x ∈ S.ShiftChainCondition :=
  mapsTo_cone_of_continuous (S.lipschitz_renameCone g).continuous (fun _ _ h => ⟨_, (h.modularAction g).1⟩) fun a _ h => ⟨a, boundedStepSet.modularAction h g⟩
theorem truncate_mem_boundedStepSet (a : ℝ≥0) : ∀ x ∈ S.ShiftChainCondition, S.truncateCone a x ∈ S.boundedStepSet (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => DegreeCompatible.truncate_mem_boundedStepSet hy a
theorem renameCone_one (x : S.ambientCone) : S.renameCone 1 x = x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  exact (S.renameCone_mk 1 p).trans (MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i)))
theorem renameCone_mul (g h : ProjectiveVarieties2) (x : S.ambientCone) : S.renameCone (g * h) x = S.renameCone g (S.renameCone h x) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [S.renameCone_mk, S.renameCone_mk, S.renameCone_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem renameCone_box (g : ProjectiveVarieties2) (x z : S.ambientCone) : S.renameCone g (x ⊞₂ z) = S.renameCone g x ⊞₂ S.renameCone g z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 z
  obtain ⟨w, hw, sum⟩ := MetricUltralimit.exists_box_representative p q
  obtain ⟨w', hw', sum'⟩ := MetricUltralimit.exists_box_representative (ScaledSequenceSpace.modularAction g p) (ScaledSequenceSpace.modularAction g q)
  rw [sum, S.renameCone_mk, S.renameCone_mk, S.renameCone_mk, sum']
  refine MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toEquivariantModel.actOn_add (g i) _ _)
theorem renameCone_smul (g : ProjectiveVarieties2) (t : ℝ≥0) (x : S.ambientCone) : S.renameCone g (t • x) = t • S.renameCone g x := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  rw [MetricUltralimit.smul_mk2, S.renameCone_mk, S.renameCone_mk, MetricUltralimit.smul_mk2]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => S.A.toEquivariantModel.actOn_smul (g i) t (p.val i))
theorem gram_renameCone (g : ProjectiveVarieties2) (x z : S.ambientCone) : MetricCone.pairing2 (S.renameCone g x) (S.renameCone g z) = MetricCone.pairing2 x z := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 x
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 z
  rw [S.renameCone_mk, S.renameCone_mk]
  refine tendsto_nhds_unique (MetricUltralimit.tendsto_scaled_inner _ _) ((MetricUltralimit.tendsto_scaled_inner p q).congr fun i => ?_)
  exact congrArg _ (S.A.toEquivariantModel.inner_actOn (g i) (p.val i) (q.val i)).symm
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
