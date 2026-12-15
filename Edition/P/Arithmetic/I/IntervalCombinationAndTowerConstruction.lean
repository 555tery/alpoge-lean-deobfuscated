/- Reading edition
Constructs a combination system satisfying the fiber identity and density condition,
together with compatible transfer sites representing each interval’s individual level
generators.
-/

import P.CoordinateModels.S.SeparatedIntervalFrameApproximation
import P.PrimeCoordinates.G.GaussianRowMixingAndInterpolationError
import P.PrimeCoordinates.P.PrimeFieldClosureThirdElement
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels MetricCone PrimeCoordinates

private def ofSharedIntervalData {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D :
    WeightedSupportSystem W} {n : ℕ} {η l : ℝ}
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
      LevelFunction.mul (upperThreshold η l) (T.G j)) (T.prime_shift_invariant j hj) hE hs
  three_sample_row_interpolation _ hj _ hr _ _ hE := WeightedStepFiberCompatibility.three_sample_row_interpolation
      T hj hE h.hScaledBound8 hr
  scaled_q_bounds j hj ρ hρ E hE := ⟨(T.scaled_q_approximation j hj ρ hρ).1.outputNode E hE, (T.scaled_q_approximation j hj ρ hρ).2 E hE⟩
  stabilizerProj_eq_smul_f j hj ϱ hGammaLe10 E E' hE := by
    have line : PrimeCoordinates.linearCombo E E' p = fun ω => E ω + p * E' ω :=
        funext fun ω => by rw [PrimeCoordinates.linearCombo, Int.cast_natCast]
    exact line ▸ T.stabilizerProj_eq_smul_prepend_up2 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hGammaLe10) E E' hE
  row_interpolation_of_alpha_lower _ hj _ _ s _ _ _ hk hc hα hα₁ hE :=
      WeightedStepFiberCompatibility.row_interpolation_of_alpha_lower T hj hE hk hc h hα hα₁ s
  q_row_interpolation_dist_le _ hj _ _ s _ _ hk hc hE := WeightedStepFiberCompatibility.q_row_interpolation_dist_le T hj hE hk hc s


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def hasLevelRealization {l : ℝ} (S : ImportedHeightTransferSite W n l η) : Prop :=
  ∃ (D : WeightedSupportSystem S.W) (L : OrderedLevels D η l), ∀ j, S.T.G j = (L.G j).up n

private def shiftedUnitUnion2 (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, joinShiftedUnit η l

private theorem is_open_shifted_unit_union : IsOpen (shiftedUnitUnion2 η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem shifted_unit_union_subset_admissible_window (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) :
    shiftedUnitUnion2 η Λ ⊆ admissibleWindow p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem scale_pos_of_dyadic_port_routing (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero :
    Λ.Nonempty) : 0 < intervalFirstMomentSum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNonzero
  obtain ⟨-, hEtaPos, hEtaLt, hRoutingLower, -⟩ := h.par l hl
  have hLoPos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < upperWindow η l := by rw [lo, upperWindow]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem within_bounds_of_dyadic_port_routing (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero :
    Λ.Nonempty) (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : withinBounds p (indicatorWeight (shiftedUnitUnion2 η Λ)) lam where
  pf := isWindowWeight_identityIndicator is_open_shifted_unit_union.measurableSet (shifted_unit_union_subset_admissible_window hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlMem, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlMem))
  pos := (routing_union_moments h hl).1 ▸ scale_pos_of_dyadic_port_routing h hNonzero

open Classical in
private theorem of_comb_eq_ordered_levels [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) (h :
    DigitCombination.SeparatedWindows p η Λ)
    (L : ∀ l : Λ, OrderedLevels D η l) (𝒥 : CombinationSystem W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    HasFrameApproximation 𝒥 := by
  intro hNonzero hI lam hl
  have ok := within_bounds_of_dyadic_port_routing h hNonzero hI hl
  obtain ⟨hMoments, hApproxAux, controlled_approx_of_same_point⟩ := routing_union_moments h hl
  have zeta := S.scheme_tensor_admissible (n := n) ok.pf ok.le
  have exact := S.exact is_open_shifted_unit_union (shifted_unit_union_subset_admissible_window hI) ok n
  rw [shiftedUnitUnion2, hMoments] at zeta exact
  rw [hApproxAux] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, Uniform2 E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (RowInterpolation.nondegenerate_reduce j.2 hE)).symm
  have steps : isWindowWeight p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) := isWindowWeight.sum2 fun l hl =>
      (isWindowWeight_windowIndicator (hI l hl)).smul _
  rw [S.schemeTensor_eq_window_comb hI 𝒥 link hE a]
  exact (S.dist_sq_comb_le ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left controlled_approx_of_same_point (by positivity))

private theorem density_of_core_pushforward (c : Core W) {𝒥 : CombinationSystem c.W' n η Λ} (h :
    HasFrameApproximation 𝒥) {targetSystem : CombinationSystem W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, targetSystem.comb E a = c.shiftIncrement (𝒥.comb E a)) :
    HasFrameApproximation targetSystem := by
  intro hNonzero hI lam hl
  obtain ⟨ζ, zeta, exact, controlled_approx_of_same_point⟩ := h hNonzero hI lam hl
  refine ⟨pushforwardFrame c ζ, frame_laws_pushforward c zeta, exact.shiftIncrement c, fun E a hE => ?_⟩
  have schemeTensor : EffectiveMixedShimuraModelForm.schemeTensor targetSystem E a =
      c.shiftIncrement (EffectiveMixedShimuraModelForm.schemeTensor 𝒥 E a) := e _ _
  rw [schemeTensor]
  exact (congrArg (· ^ 2) (c.isometry_pushforward.dist_eq _ _)).trans_le (controlled_approx_of_same_point E a hE)

open Classical in
theorem exists_combination_with_level_sites (W : ResidueClosureModel p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : CombinationSystem W n η Λ, (𝒥.SatisfiesFiberIdentity ∧ HasFrameApproximation 𝒥) ∧ ∀ l : Λ,
        ∃ S : ImportedHeightTransferSite W n l η, hasLevelRealization S ∧ ∀ (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.shiftIncrement (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := exists_dense_core (exists_ne_zero_and_ne_one p) W
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := c.W')
  obtain ⟨S⟩ := scheme_nonempty D hp
  have h : ∀ l ∈ Λ, PrimeCoordinates.Orthogonal2 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, OrderedLevels D η l := fun l => (exists_lp_isometry_of_opposite_pairs (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_model (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := exists_system_recovering_tower h hd T hp ⟨h0, h4⟩
  obtain ⟨targetSystem, hK', e'⟩ := c.exists_pushforward_combination_family 𝒥 hK
  have ex : HasFrameApproximation 𝒥 := of_comb_eq_ordered_levels S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨targetSystem, ⟨hK', density_of_core_pushforward c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.size2 Unit, c.g,
      c.F, ofSharedIntervalData (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.shiftIncrement (e l j E hE))⟩⟩

end ArithmeticCore.E.PreliminaryApproximation
