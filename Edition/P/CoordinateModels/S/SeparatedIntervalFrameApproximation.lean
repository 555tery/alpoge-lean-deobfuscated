/- Reading edition
Combines interval models and scheme estimates to construct combination systems with
approximating frames, explicit squared distance bounds and a separated scale approximation
consequence.
-/

module
public import P.CoordinateModels.S.SpreadFromBlockFiltrations
public import P.PrimeCoordinates.S.SeparatedScaleApproximationProperty
public import P.PrimeCoordinates.T.TowerInterpolationConstants
import P.CoordinateModels.L.LiftedIntervalDimensionModel
import P.PrimeCoordinates.P.PrimeFieldClosureThirdElement
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts
import P.PrimeCoordinates.G.GaussianRowMixingAndInterpolationError
import P.PrimeCoordinates.A.ArithmeticApproximationInductionSteps
import P.PrimeCoordinates.G.GradedApproximationInduction
import all P.PrimeCoordinates.I.IntervalModelTowerAssembly
import all P.PrimeCoordinates.U.UniformArithmeticTowerApproximation

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates

def intervalFirstMomentSum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperWindow η l ^ 2 - lo η l ^ 2) / 2
def intervalLengthSum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (upperWindow η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def HasFrameApproximation (𝒥 : CombinationSystem W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, upperWindow η l ≤ lam) →
      ∃ ζ : EffectiveMixedShimuraModelForm.PrimePowerCombination W n,
    EffectiveMixedShimuraModelForm.PrimePowerCombinationLaws ζ (intervalFirstMomentSum η Λ) (intervalLengthSum η Λ) lam ∧
        IsAdmissibleZeta ζ (intervalFirstMomentSum η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      Uniform2 (fun ω α => E α ω) →
      dist (ζ E a) (EffectiveMixedShimuraModelForm.schemeTensor 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η *
          lam) ^ 2 * (Λ.card * dyadicScale η))

set_option linter.unusedSectionVars false in
theorem exists_lifted_interval_model [W.IsDense] {D : WeightedSupportSystem W} {l : ℝ} (h :
    PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) (n : ℕ) :
    ∃ T : IntervalDimensionModel D n η l, ∀ j, T.G j = (L.G j).up n :=
  WeightedStepFiberCompatibility.nonempty_interval_dimension_model h L n

private def shiftedUnitUnion (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, joinShiftedUnit η l

private theorem interval_union_is_open : IsOpen (shiftedUnitUnion η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem interval_union_subset (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) :
    shiftedUnitUnion η Λ ⊆ admissibleWindow p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem interval_first_moment_sum_pos (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero :
    Λ.Nonempty) : 0 < intervalFirstMomentSum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hNonzero
  obtain ⟨-, hEtaPos, hEtaLt, hRoutingLower, -⟩ := h.par l hl
  have hLoPos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have hLoLtHi : lo η l < upperWindow η l := by rw [lo, upperWindow]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem interval_union_weight_within_bounds (h : DigitCombination.SeparatedWindows p η Λ) (hNonzero :
    Λ.Nonempty) (hI : ∀ l ∈ Λ, joinShiftedUnit η l ⊆ admissibleWindow p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, upperWindow η l ≤ lam) : withinBounds p (indicatorWeight (shiftedUnitUnion η Λ)) lam where
  pf := isWindowWeight_identityIndicator interval_union_is_open.measurableSet (interval_union_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlMem, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlMem))
  pos := (routing_union_moments h hl).1 ▸ interval_first_moment_sum_pos h hNonzero

open Classical in
private theorem frame_approximation_of_scheme [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) (h :
    DigitCombination.SeparatedWindows p η Λ)
    (L : ∀ l : Λ, OrderedLevels D η l) (𝒥 : CombinationSystem W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    HasFrameApproximation 𝒥 := by
  intro hNonzero hI lam hl
  have ok := interval_union_weight_within_bounds h hNonzero hI hl
  obtain ⟨hMoments, hApproxAux, controlled_approx_of_same_point⟩ := routing_union_moments h hl
  have zeta := S.scheme_tensor_admissible (n := n) ok.pf ok.le
  have exact := S.exact interval_union_is_open (interval_union_subset hI) ok n
  rw [shiftedUnitUnion, hMoments] at zeta exact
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

private theorem HasFrameApproximation.transfer_along_core_comb (c : Core W) {𝒥 : CombinationSystem c.W' n η Λ}
    (h : HasFrameApproximation 𝒥) {targetSystem : CombinationSystem W n η Λ}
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
theorem exists_combination_with_frame_approx (W : ResidueClosureModel p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : CombinationSystem W n η Λ, (𝒥.SatisfiesFiberIdentity ∧ HasFrameApproximation 𝒥) ∧ ∀ l : Λ,
        ∃ S : ImportedHeightTransferSite W n l η, ∀ (j : Fin n) E, Uniform2 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.shiftIncrement (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := exists_dense_core (exists_ne_zero_and_ne_one p) W
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := c.W')
  obtain ⟨S⟩ := scheme_nonempty D hp
  have h : ∀ l ∈ Λ, PrimeCoordinates.Orthogonal2 p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, OrderedLevels D η l := fun l => (exists_lp_isometry_of_opposite_pairs (h l l.2)).some
  choose T hT using fun l : Λ => exists_lifted_interval_model (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := exists_system_recovering_tower h hd T hp ⟨h0, h4⟩
  obtain ⟨targetSystem, hK', e'⟩ := c.exists_pushforward_combination_family 𝒥 hK
  have ex : HasFrameApproximation 𝒥 := frame_approximation_of_scheme S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨targetSystem, ⟨hK', ex.transfer_along_core_comb c e'⟩, fun l => ⟨⟨c.W', c.φ, c.size2 Unit, c.g, c.F,
      towerConstantsOfData (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.shiftIncrement (e l j E hE))⟩⟩
end Prime

theorem separated_approx_of_degree_estimates {A : ArithmeticModel} (d : DegreeTheory A) {C} (h : d.DegreeEstimates C) :
    SeparatedScaleApproximation d fun p _ _ _ 𝒥 => HasFrameApproximation (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := exists_uniform_tower_approx_exponent (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_of_lambda_in_log_pow_band (hc.and ((eventually_size_and_log_bounds n (C₀ :=
      C₀) (by omega)).and (eventually_scale_pos.and (eventually_mul_lambda_pow_le_J 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hIndexJ ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have hLogInvSq : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_combination_with_frame_approx (p := p) (A.res p) n _ Λ hη hLogInvSq (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hIndexJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSizeBound ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, badLocus, hBadCard, hGood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, badLocus, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hBadCard, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.residueRatio, Sc.t, Sc.etaOfScale]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOn : DependsOn (fun ω => E ω ≠ project2 _ L ω) (I : Set CoordSlot) := fun ω ω' hω => by
      simp only [project2, dependsOn_iff_kerOn.2 hI hω, dependsOn_iff_kerOn.2 hI' hω]
    have := hGood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_local hDependsOn).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.invLogPow, Sc.t]; linarith)

end AuxiliaryTheory.CoordinateModels
