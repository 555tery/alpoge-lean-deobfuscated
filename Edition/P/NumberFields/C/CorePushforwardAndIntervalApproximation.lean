/- Reading edition
Proves that core pushforward preserves Witt frame base laws and block torus approximation,
then bounds approximation errors for combinations associated with unions of intervals.
-/

import P.NumberFields.S.ShearEstimatesAndBlockTorusAssembly
import P.NumberFields.F.FrobeniusDigitTorusApproximation
import P.NumberFields.T.TwoShearInterpolationAssembly
import P.NumberFields.P.PairedRowShearsAndTwoRowGramBounds
import P.NumberFields.R.RayCutDecompositionAndFrobenius
import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly
import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.PrimeCoordinates.G.GaussianRowMixingAndInterpolationError

namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem block_torus_of_level_compatibility : BlockTorusOfLevelCompatibility :=
  block_torus_of_translation_estimates affine_torus_approx_of_column_compat torus_pair_approximation_of_shears
      witt_translation_approximation embedded_coord_pair_compatibility
      embedded_pair_last_digit_agreement
    block_torus_of_uniform_models

end ArithmeticCore.NumberFields.AuxiliaryEstimates

namespace ArithmeticCore.NumberFields

theorem two_row_bound_of_row_gram_bound : TwoRowBoundOfRowGramBound :=
  AuxiliaryEstimates.SaturatedFiltration.interpolation_bound_of_two_shears AuxiliaryEstimates.SaturatedFiltration.adjacent_shears_box_eq_prime_power AuxiliaryEstimates.SaturatedFiltration.adjacent_level_gram_identities
      AuxiliaryEstimates.SaturatedFiltration.scaled_distance_bound_of_gram
    AuxiliaryEstimates.SaturatedFiltration.adjacent_gram_bound_of_row_bound AuxiliaryEstimates.SaturatedFiltration.residue_interp_dist_box_le_tail

end ArithmeticCore.NumberFields

section

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel Core)

namespace CorePushforwardPreservation
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W) {n : ℕ}

theorem core_preserves_dim : FiniteRankModel.PreservesDim c.φ := c.size2

theorem core_map_torus_action (N : GradingRep c.W'.M) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) (x : c.W'.M.F) :
    c.shiftIncrement (unitAction2 (N.tor p D t) • x) = unitAction2 ((N.map (core_preserves_dim c)).tor p D t) • c.shiftIncrement x := by
  rw [← N.map_tor (core_preserves_dim c)]
  exact mapFilt_unitAction (core_preserves_dim c) _ x

theorem core_controlled_approx_iff {x y : c.W'.M.F} {δ : ℝ} : ControlledApprox (c.shiftIncrement x)
    (c.shiftIncrement y) δ ↔ ControlledApprox x y δ :=
  approx_mapFilt_iff (core_preserves_dim c)

theorem core_map_cancels_on_steps (N : GradingRep c.W'.M) {x : c.W'.M.F} (h : N.CancelsOnSteps x) :
    (N.map (core_preserves_dim c)).CancelsOnSteps (c.shiftIncrement x) :=
  (PrimeCoordinates.mapFiltration_cancelsOnSteps_iff c.φ ((core_preserves_dim c) Unit)).2 h

theorem pushforward_column_torus_compat {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n} {A : Type} [Fintype A]
    [DecidableEq A]
    {Z : A → SampleDomain → ZMod (p ^ n)} {l : A} {N : GradingRep c.W'.M} (h : ColumnTorusCompatibility ζ ξ Z l N) :
    ColumnTorusCompatibility (pushforwardFrame c ζ) (fun Z w a => c.shiftIncrement (ξ Z w a)) Z l (N.map (core_preserves_dim c)) := by
  refine ⟨fun a => core_map_cancels_on_steps c N (h.1 a), fun w a t hw => ?_⟩
  obtain ⟨C, hC⟩ := h.2 w a t hw
  refine ⟨C, hC.mono fun D hD => ?_⟩
  beta_reduce at hD ⊢
  rw [← core_map_torus_action]
  exact (core_controlled_approx_iff c).2 hD

variable [NeZero p]

theorem pushforward_witt_frame_base_laws {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n}
    (h : WittFrameBaseLaws ζ ξ) :
    WittFrameBaseLaws (pushforwardFrame c ζ) fun Z w a => c.shiftIncrement (ξ Z w a) where
  base E a hE := congrArg c.shiftIncrement (h.base E a hE)
  pull Z L w a hDataZ hL hw := congrArg c.shiftIncrement (h.pull Z L w a hDataZ hL hw)
  hEquivariant Z w a g hDataZ hw := (c.pushforward_action g _).symm.trans (congrArg c.shiftIncrement (h.hEquivariant Z w a g hDataZ hw))
  congr Z w w' a hDataZ hw hd := congrArg c.shiftIncrement (h.congr Z w w' a hDataZ hw hd)
  torusElement Z l hDataZ := by
    obtain ⟨_, hN⟩ := h.torusElement Z l hDataZ
    exact ⟨_, pushforward_column_torus_compat c hN⟩
  remove_basic_tensor := by
    intro _ B _ _ _ _ Z Z' hDataZ hZ'
    obtain ⟨V, hV, hV', tor⟩ := h.remove_basic_tensor (B := B) Z Z' hDataZ hZ'
    refine ⟨V, hV, hV', fun b => ?_⟩
    obtain ⟨_, k, k'⟩ := tor b
    exact ⟨_, pushforward_column_torus_compat c k, pushforward_column_torus_compat c k'⟩
  shearMatrix E a α γ i χ ne hE hl := congrArg c.shiftIncrement (h.shearMatrix E a α γ i χ ne hE hl)

omit [NeZero p] in
theorem mapFiltration_comp2 {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {φ :
    Ω.toSubmoduleModel.Hom c.W'.M.toSubmoduleModel} (h : FiniteRankModel.PreservesDim φ)
    (x : Ω.F) :
    FiniteRankModel.mapFiltration (c.φ.comp φ) (h.comp (core_preserves_dim c) Unit) x =
        c.shiftIncrement (FiniteRankModel.mapFiltration φ (h Unit) x) :=
        Filtration2.ext rfl

def pushforwardBlockData {ζ : PrimePowerCombination c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ} {E : σ × Bool → SampleDomain → ZMod (p ^ n)}
    (b : BlockData ζ κ j E) : BlockData (pushforwardFrame c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  size2 β := (b.size2 β).comp (core_preserves_dim c)
  trace_zero_on_real_span β β' N N' ne hN hN' := by
    rw [mapFiltration_comp2 c (b.size2 β), mapFiltration_comp2 c (b.size2 β'), (c.gram_norm_pushforward _ _).1,
        b.trace_zero_on_real_span β β' N N' ne hN hN']
  shiftValue β y i hi := by rw [mapFiltration_comp2 c (b.size2 β), b.shiftValue β y i hi]; rfl
  unitValue β i hi := by rw [mapFiltration_comp2 c (b.size2 β), b.unitValue β i hi]; rfl

theorem pushforward_block_torus_approx {ζ : PrimePowerCombination c.W' n} {ξ : WittFrameCombination c.W' n} {κ : ℝ}
    (h : blockTorusApproximation ζ ξ κ) :
    blockTorusApproximation (pushforwardFrame c ζ) (fun Z w a => c.shiftIncrement (ξ Z w a)) κ := by
  intro σ _ _ j hj E hE
  obtain ⟨b, hb⟩ := h j hj E hE
  refine ⟨pushforwardBlockData c b, fun β z => ?_⟩
  obtain ⟨C, hC⟩ := hb β z
  refine ⟨C, hC.mono fun D hD x hx => ?_⟩
  have key := (approx_mapFilt_iff (core_preserves_dim c)).2 (hD x hx)
  rw [mapFilt_unitAction (core_preserves_dim c), map_wittTorusProduct _ _ (core_preserves_dim c)] at key
  exact key

end CorePushforwardPreservation

theorem core_pushforward_preservation : CorePushforwardPreservation := fun _ _ _ _ c _ _ _ _ =>
  ⟨CorePushforwardPreservation.pushforward_witt_frame_base_laws c, CorePushforwardPreservation.pushforward_block_torus_approx c⟩

end ArithmeticCore.NumberFields

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels MetricCone PrimeCoordinates

private def ofSharedIntervalData2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
    {n : ℕ} {η l : ℝ}
    (T : IntervalDimensionModel D n η l) (h : PrimeCoordinates.Orthogonal2 p η l) : TowerConstants2 W n l η where
  G := T.G
  q := T.q
  f := T.f
  generator_zero_level E _ := T.generator_zero_level E
  up_symmetric := T.up_symmetric
  G_le_self j hj := T.generator_mono j j le_rfl hj
  G_neg_eq j hj E hE := by simpa using T.generator_unit_invariant j hj (-1) E hE
  G_eq_of_congr j hj E E' _ _ := T.G_eq_of_congr j hj E E'
  generator_mono := T.generator_le_smul_partition
  G_norm_sq_and_gaussian_moments j hj E hE := ⟨(T.gram_partition_generator j hj E hE).2,
      WeightedStepFiberCompatibility.hasGaussianMoments_growth_level T (by linarith [h.hScaledBound8]) hj hE⟩
  equivariant_polar_family_of_weights j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _
        hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  weighted_family_le_of_le j hj α hα := by
    simpa only [WeightedStepFiberCompatibility.geodesicPoint_eq_mixRows _ _
        hα.1] using (T.equivariant_polar_family_of_weights j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  growth_geodesic_moments_and_bounds _ hj _ hα _ hE := WeightedStepFiberCompatibility.growth_geodesic_moments_and_bounds T hj h hα hE
  q_equivariant := T.q_equivariant
  q_le_integrated_column_dimension := T.q_le_integrated_column_dimension
  q_norm_le := T.q_norm_le
  prepend_digit_symmetric := T.prepend_digit_symmetric
  stage_identity := T.prepend_digit_le_partition
  f_norm_sq_eq := T.f_norm_sq_eq
  q_join_G_gaussian_moments j hj E₁ E₂ hE := (T.gaussian_moments_and_box j hj 1 le_rfl E₁ E₂ hE).2.2.2
  box_line_eq_of_sub_dvd_by_prime2 j hj _ _ _ _ hE hs :=
      WeightedStepFiberCompatibility.PrimeShiftInvariant.box_line_eq_of_sub_dvd_by_prime (y :=
      LevelFunction.mul (upperThreshold η l) (T.G j))
      (T.prime_shift_invariant j hj) hE hs
  three_sample_row_interpolation _ hj _ hr _ _ hE := WeightedStepFiberCompatibility.three_sample_row_interpolation
      T hj hE h.hScaledBound8 hr
  scaled_q_bounds j hj ρ hρ E hE := ⟨(T.scaled_q_approximation j hj ρ hρ).1.outputNode E hE,
      (T.scaled_q_approximation j hj ρ hρ).2 E hE⟩
  stabilizerProj_eq_smul_f j hj ϱ hGammaLe10 E E' hE := by
    have line : PrimeCoordinates.linearCombo E E' p = fun ω => E ω + p * E' ω := funext fun ω => by
      rw [PrimeCoordinates.linearCombo, Int.cast_natCast]
    exact line ▸ T.stabilizerProj_eq_smul_prepend_up2 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hGammaLe10) E E' hE
  row_interpolation_of_alpha_lower _ hj _ _ s _ _ _ hk hc hα hα₁ hE :=
      WeightedStepFiberCompatibility.row_interpolation_of_alpha_lower T hj hE hk hc h hα hα₁ s
  q_row_interpolation_dist_le _ hj _ _ s _ _ hk hc hE := WeightedStepFiberCompatibility.q_row_interpolation_dist_le T hj hE hk hc s

section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def intervalUnion (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, joinShiftedUnit η l

private theorem is_open_interval_union : IsOpen (intervalUnion η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem interval_union_subset_admissible_window (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) :
    intervalUnion η Λ ⊆ admissibleWindow p :=
  Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem routing_scale_pos_of_nonempty (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero :
    Λ.Nonempty) : 0 < intervalFirstMomentSum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNonzero
  obtain ⟨-, hEtaPos, hEtaLt, hRoutingLower, -⟩ := h.par l hl
  have hLoPos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < upperWindow η l := by rw [lo, upperWindow]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem union_bound_of_dyadic_port_routing (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : withinBounds p (indicatorWeight (intervalUnion η Λ)) lam where
  pf := isWindowWeight_identityIndicator is_open_interval_union.measurableSet (interval_union_subset_admissible_window hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlMem, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlMem))
  pos := (routing_union_moments h hl).1 ▸ routing_scale_pos_of_nonempty h hNonzero

omit [NeZero p] in
private theorem interval_union_log_integrals (h : DigitCombination.SeparatedWindows p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ,
    upperWindow η l ≤ lam) :
    logInner p (indicatorWeight (intervalUnion η Λ)) (indicatorWeight (intervalUnion η Λ)) = intervalFirstMomentSum η Λ ∧
        logIntegral p (indicatorWeight (intervalUnion η Λ)) = intervalLengthSum η Λ :=
  ⟨(routing_union_moments h hl).1, (routing_union_moments h hl).2.1⟩

open Classical in
private theorem interval_union_scheme_dist_sq_le [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) (h :
    DigitCombination.SeparatedWindows p η Λ)
    (L : ∀ l : Λ, OrderedLevels D η l) (𝒥 : CombinationSystem W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
          ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0} (ok : withinBounds p (indicatorWeight (intervalUnion η Λ)) lam)
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : Uniform2 (fun ω α => E α ω)) :
    dist (S.trivial_of_quartic_vanish (indicatorWeight (intervalUnion η Λ)) n E a)
        (EffectiveMixedShimuraModelForm.schemeTensor 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * dyadicScale η)) := by
  obtain ⟨-, -, hLinkProp⟩ := routing_union_moments h hl
  have link : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (RowInterpolation.nondegenerate_reduce j.2 hE)).symm
  have steps : isWindowWeight p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) :=
      isWindowWeight.sum2 fun l hl => (isWindowWeight_windowIndicator (hI l hl)).smul _
  rw [S.schemeTensor_eq_window_comb hI 𝒥 link hE a]
  exact (S.dist_sq_comb_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left hLinkProp (by positivity))

end Windows

open Classical in
theorem interval_combination_of_scheme : ReductionToCoreAuxiliaryEstimates := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := exists_dense_core (exists_ne_zero_and_ne_one p) W
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := c.W')
  obtain ⟨S⟩ := scheme_nonempty D hp
  have h : ∀ l ∈ Λ, PrimeCoordinates.Orthogonal2 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, OrderedLevels D η l := fun l => (exists_lp_isometry_of_opposite_pairs (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_model (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := exists_system_recovering_tower h hd T hp ⟨h0, h4⟩
  obtain ⟨hKBase, hK', e'⟩ := c.exists_pushforward_combination_family 𝒥 hK
  have hw : DigitCombination.SeparatedWindows p η Λ := ⟨h, hd⟩
  refine ⟨hKBase, ⟨hK', fun hNonzero hI lam hLamBound => ?_⟩, fun l =>
      ⟨⟨c.W', c.φ, c.size2 Unit, c.g, c.F, ofSharedIntervalData2 (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.shiftIncrement (e l j E hE))⟩⟩
  have ok := union_bound_of_dyadic_port_routing hw hNonzero hI hLamBound
  obtain ⟨ξ, hξ⟩ := sc p W c D S (intervalUnion η Λ) lam m is_open_interval_union (interval_union_subset_admissible_window hI) ok
  obtain ⟨hwFst, hwSnd⟩ := interval_union_log_integrals hw hLamBound
  have zeta := S.scheme_tensor_admissible (n := m + 1) ok.pf ok.le
  rw [hwFst, hwSnd] at zeta
  rw [hwFst] at hξ
  refine ⟨pushforwardFrame c (S.trivial_of_quartic_vanish (indicatorWeight (intervalUnion η Λ)) (m + 1)), ξ,
      frame_laws_pushforward c zeta, hξ, fun E a hE => ?_⟩
  have schemeTensor : EffectiveMixedShimuraModelForm.schemeTensor hKBase E a =
      c.shiftIncrement (EffectiveMixedShimuraModelForm.schemeTensor 𝒥 E a) := e' _ _
  rw [schemeTensor]
  exact (congrArg (· ^ 2) (c.isometry_pushforward.dist_eq _ _)).trans_le
    (interval_union_scheme_dist_sq_le S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hLamBound E a hE)

end ArithmeticCore.NumberFields

end

end
