/- Reading edition
Constructs a limit lattice from adapted finite places, establishes inequalities for
normalized residue counts, and represents lattice expressions by finite reductions.
-/

module

public import P.Auxiliary.F.FlatLatticePairsAndJoinDefectBounds
public import P.Auxiliary.F.FlatLiftsAtContinuousFiltrationSteps
public import P.Auxiliary.W.WeightedPlaceRelationBounds
public import P.Auxiliary.P.PrimeReductionFiltrationLimits
public import P.CoordinateModels.W.WittShearsAndWeightedFiltrations
public import P.CoordinateModels.A.AdaptedGaussianFinitePlaces
public import P.Auxiliary.F.FinitePlaceHeightEstimateModel

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm EffectiveMixedShimuraModelForm.FinitePlace2 ValuedLattice

variable {R : GrowthScale}

def unitHeightEstimateModel (S : FinitePlace2 R) (hn : 0 < R.n) : HeightEstimateModel R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.toHeightEstimateModel2 hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (GrowthScale.exponential_bound_const _)

structure Data2 (X : ExponentVector) (R : GrowthScale) (τ : Fin 7 → ℝ≥0) where
  S : IsAdapted2 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : IsPlaneNorm R.n → IntegerProcess
  hCoordFamily : R.JointBoxLaw Z (branchGrowthSequence R τ)
  E : ∀ p : ℕ × Nat.Primes, IsPlaneNorm R.n → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.PrimePowerApproximation Z E

namespace Data2
variable {X : ExponentVector} {τ : Fin 7 → ℝ≥0} (d : Data2 X R τ)

abbrev T : FinitePlace2 R := d.S.toFinitePlace2
def s : ℝ := √d.T.κ
def point2 (y : CoordinateFamily IntegerSequence) (s t : SignedDigitExpansion R.n → ℝ≥0) : d.T.X := weightedWittPoint (unitHeightEstimateModel d.T d.hn) d.Z y s t
def filtration (y : CoordinateFamily IntegerSequence) : d.T.X := d.point2 y (fun β => τ β.slot) 0
def val (x : StageDatum (CoordinateFamily IntegerSequence) R.n) : d.T.LimitLattice := (d.T.copyIndex (d.point2 x.y x.s x.t)).step (x.β * d.s)
def IsFlatAt (z : CoordinateFamily IntegerSequence) : Set d.T.LimitLattice := {U | ∃ V, d.T.weightLevelSet V = U ∧ d.T.IsFlatAt (d.filtration z) V}
def finiteIndex (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.LimitLattice) : ℝ := d.T.residueCount u (g * d.s) (d.T.outputMatrix U) (d.T.outputMatrix U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.numerator p.1)

theorem scale_pos : 0 < d.s := Real.sqrt_pos.2 d.T.growth
include d in
theorem zero_admissible : IsAdmissibleExtension R τ 0 := zero_admissible2 fun l => (d.hτ l).1

variable {y z : CoordinateFamily IntegerSequence} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : IsAdmissibleExtension R τ y) : d.T.exists_geometric_base_change.Top (P₀ R) (d.filtration y) :=
  witt_filtration_top (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2

theorem point_to_model_eq_zero_family (hy : IsAdmissibleExtension R τ y) {s t : SignedDigitExpansion R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.slot = 0) : d.point2 y s t = d.point2 0 s t :=
  weighted_point_eq_zero_family (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy h

theorem point_to_model_add (hy : IsAdmissibleExtension R τ y) (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) :
    d.point2 y (s + s') (t + t') = d.point2 y s t ⊞ d.point2 y s' t' :=
  weighted_point_add (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy s s' t t'

theorem exists_smul_pointToModel_action (hy : IsAdmissibleExtension R τ y) (ξ : ℝ≥0) (s t : SignedDigitExpansion R.n → ℝ≥0) : d.point2 y (ξ • s) (ξ • t) = ξ • d.point2 y s t :=
  weighted_point_smul (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy ξ s t

theorem degree_eq_gram_filtration (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) : d.T.D (d.point2 y s t) = pairing2 (d.point2 y s t) (d.filtration y) :=
  degree_eq_gram_witt_filtration (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy s t

theorem gram_pointToModel_pair (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) : pairing2 (d.point2 y s 0) (d.point2 y 0 t) = 0 :=
  gram_opposite_weights_eq_zero (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy s t

theorem upperRay (hy : IsAdmissibleExtension R τ y) (t : SignedDigitExpansion R.n → ℝ≥0) : d.T.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) (d.filtration y) (d.point2 y 0 t) :=
  weighted_points_pairing_box_lower (W := unitHeightEstimateModel d.T d.hn) d.hn d.hCoordFamily hy inf_u0_withinBounds_and_depth.1 (inf_u0_withinBounds_and_depth.2.symm ▸ one_pos) _ _ _ _

theorem point_to_model_integral_basis_change (hy : IsAdmissibleExtension R τ y) (s t : SignedDigitExpansion R.n → ℝ≥0) :
    d.T.IntegralChangeOfBasis (d.point2 y s t) fun p => d.T.ζ p (survives (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.combination_integralChange (fun α => ⟨_, (joint_box_law_shear d.hCoordFamily hy).coordinate2 α⟩) (prime_power_approx_shear d.hat) _

theorem continuous_val_step {x : StageDatum (CoordinateFamily IntegerSequence) R.n} (hy : IsAdmissibleExtension R τ x.y) (hx : x.SlotIndex) :
    Continuous fun c => AuxiliaryTheory.val ((d.T.copyIndex (d.point2 x.y x.s x.t)).step c) := by
  refine (d.point_to_model_integral_basis_change hy _ _).continuous_val_step_of_gaussian (fun e => ?_) ?_
  · have := (weighted_point_eq_zero_iff (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (prime_power_approx_shear (y := x.y) d.hat).1] with p hp hu using hp _ _ hu

theorem val_mem_tight (x : StageDatum (CoordinateFamily IntegerSequence) R.n) (hy : IsAdmissibleExtension R τ x.y) (hx : x.SlotIndex) : d.val x ∈ d.IsFlatAt x.y := by
  have e : d.T.basePairing (d.point2 x.y x.s x.t) (d.filtration x.y) = d.T.D (d.point2 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.degree_eq_gram_filtration hy _ _).trans_le (d.T.exists_geometric_base_change.gramLe _ _ _ inf_u0_withinBounds_and_depth.1))
  obtain ⟨V, hV, h⟩ := exists_liftStep _ (d.continuous_val_step hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem tight_zero (y : CoordinateFamily ℤ) : d.IsFlatAt (fun l => (y l : IntegerSequence)) = d.IsFlatAt 0 := by
  have e : d.T.exists_geometric_base_change.ν (P₀ R) (d.filtration fun l => (y l : IntegerSequence)) = d.T.exists_geometric_base_change.ν (P₀ R) (d.filtration 0) :=
    inf_valuation_int_family_eq_zero (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily d.T.scale_transfer_props inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2 y
  simp only [IsFlatAt, is_flat_at_iff_of_nu_eq e]

theorem gridCorner (t : SignedDigitExpansion R.n → ℝ≥0) (U : d.T.LimitLattice) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.point2 0 0 0 = 0 := (weighted_point_eq_zero_iff (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily d.zero_admissible).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, copyIndex_preservesGram.topPath, Filtration2.zero_step, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.point_to_model_add d.zero_admissible 0 0 f g
    rw [add_zero] at this
    rw [this, copyIndex_preservesGram.box]
    simpa using (le_inf hf hg).trans (Filtration2.inf_steps_le_add_step _ _ 0 0)
  | single β ξ =>
    have := d.exists_smul_pointToModel_action d.zero_admissible ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, copyIndex_preservesGram.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [MetricCone.zero_smul', Filtration2.zero_step, ite_eq_left le_rfl]
      exact le_top
    · rw [Filtration2.smul_step_of_ne_zero hξ, zero_div]
      exact h β

theorem finite_index_weight_level_set (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V V' : d.T.SubmoduleSequence) :
    d.finiteIndex u g (d.T.weightLevelSet V) (d.T.weightLevelSet V') = d.T.residueCount u (g * d.s) V V' / d.s := by
  rw [finiteIndex, limLocalRel_congr hu (mul_nonneg hg d.scale_pos.le) (d.T.class_representative _) (d.T.class_representative _)]

theorem rel_bound (U U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) :
    d.finiteIndex u g U U' ≤ (Place2.fin u).depth R * g * rel U U' := by
  have := stage_sequence_length_le hu (mul_nonneg hg d.scale_pos.le) (d.T.outputMatrix U) (d.T.outputMatrix U')
  rw [class_representative, class_representative] at this
  rw [finiteIndex, div_le_iff₀ d.scale_pos]
  linarith

theorem finiteIndex_triangle (U U' targetSteps : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) :
    d.finiteIndex u g U targetSteps ≤ d.finiteIndex u g U U' + d.finiteIndex u g U' targetSteps := by
  rw [finiteIndex, finiteIndex, finiteIndex, ← add_div]
  exact div_le_div_of_nonneg_right (limLocalRel_triangle hu (mul_nonneg hg d.scale_pos.le) _ _ _) d.scale_pos.le

theorem supMono (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z, d.finiteIndex u g (U₁ ⊔ U₂) U' ≤ d.finiteIndex u g U₁ U' + d.finiteIndex u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.latticeUltralimit.surj U'
  have := h₁.1.limLocalRel_sup_left_le h₂.1 hu (mul_nonneg hg d.scale_pos.le) V'
  rw [(h₁.sup_inf_and_defect_eq_zero (d.top hz) h₂).2.2, add_zero] at this
  rw [← class_sup, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos.le

theorem inf_bound (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z, d.finiteIndex u g U' (U₁ ⊓ U₂) ≤ d.finiteIndex u g U' U₁ + d.finiteIndex u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.latticeUltralimit.surj U'
  have := h₁.1.limLocalRel_inf_right_le h₂.1 hu (mul_nonneg hg d.scale_pos.le) V'
  rw [(h₁.sup_inf_and_defect_eq_zero (d.top hz) h₂).2.2, add_zero] at this
  rw [← class_inf, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos.le

theorem localPairing (s : SignedDigitExpansion R.n → ℝ≥0) (β : ℝ) (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IsAdmissibleExtension R τ z) (e : z 6 = constantLift u)
    (hs : ∀ b, s b = if SignedDigitExpansion.slot b = 6 then 1 else 0) : d.finiteIndex u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (shifted_rel_nonpos_of_nu_eq (x := d.point2 z s 0) (x' := d.point2 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.scale_pos.le) (finite_valuation_slot_six_eq_zero_family (W := unitHeightEstimateModel d.T d.hn) d.hn d.hτ d.hCoordFamily hz hu hd h2 e hs)
    (d.T.class_representative _).le ?_) d.scale_pos.le
  rw [class_representative, ← sub_mul]
  rfl

theorem hFiniteEstimate {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.LimitLattice)
    (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f')))
    (hz : IsAdmissibleExtension R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.IsFlatAt z) (hK : K ∈ d.IsFlatAt 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.slot, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.slot, γ⟩ ≤ K) :
    (∑ f, (Place2.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.finiteIndex (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.point2 z 0 (fun β => ω β.slot) = d.point2 0 0 fun β => ω β.slot := d.point_to_model_eq_zero_family hz fun _ => .inl zero_le
  have e : (d.filtration z ⊞ d.point2 0 0 (fun β => ω β.slot) : d.T.X) = d.filtration 0 ⊞ d.point2 0 0 fun β => ω β.slot := by
    rw [filtration, filtration, ← d.point_to_model_add d.zero_admissible, ← inv, ← d.point_to_model_add hz]
    exact d.point_to_model_eq_zero_family hz fun β => (hω β.slot).imp (fun h => by simp [h]) And.right
  have hi₀ := d.gram_pointToModel_pair d.zero_admissible (fun β => τ β.slot) fun β => ω β.slot
  have h := FinitePlace2.hFiniteEstimate (d.top d.zero_admissible) ((d.degree_eq_gram_filtration d.zero_admissible _ _).trans ((GramCone.inner_comm _ _).trans hi₀)) hi₀.ge
    (d.upperRay d.zero_admissible _) (inv ▸ d.upperRay hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.scale_pos.le⟩) hd
  simp only [fun f => d.finite_index_weight_level_set (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.scale_pos]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem tendsto_sigma_div_lambda : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.indexedPrimeFilter (𝓝 d.s) := by
  refine (d.T.tendstoKappa.sqrt.comp R.tendsto_fst_primesFilter).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem exists_lattice_expr_representative {x : LatticeExpression (StageDatum (CoordinateFamily IntegerSequence) R.n)} (hx : x.everyAtom fun a => IsAdmissibleExtension R τ a.y ∧ a.SlotIndex) :
    ∃ V, d.T.weightLevelSet V = x.eval d.val ∧
      d.T.RepresentsReduction V fun p => (x.map (StageDatum.map (upper_companion p.1 _))).eval (stageSubspace (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.val_mem_tight a hx.1 hx.2
    refine ⟨V, hV, (d.point_to_model_integral_basis_change hx.1 a.s a.t).approx_step_of_continuousAt (d.continuous_val_step hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendsto_sigma_div_lambda.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [class_sup, hV, hV']; rfl, h.sup2 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [class_inf, hV, hV']; rfl, h.inf2 h'⟩

theorem tendsto_lam_atTop : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.indexedPrimeFilter atTop :=
  d.T.tendsto_lam_atTop.comp R.tendsto_fst_primesFilter

theorem hundred_le_lam : Tendsto d.σ R.indexedPrimeFilter atTop := by
  refine (d.tendsto_sigma_div_lambda.pos_mul_atTop d.scale_pos d.tendsto_lam_atTop).congr' ?_
  filter_upwards [d.tendsto_lam_atTop.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.indexedPrimeFilter, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have joinShiftedUnit : ∀ᶠ p in R.indexedPrimeFilter, (p.2 : ℕ) ∈ R.joinShiftedUnit p.1 := R.eventually_primesFilter_iff.2 (R.eventually_mem_primeWindow.mono fun _ h _ => h)
  filter_upwards [d.tendsto_sigma_div_lambda.eventually_le_const (lt_add_one _), joinShiftedUnit, d.tendsto_lam_atTop.eventually_ge_atTop 1,
    d.tendsto_lam_atTop.eventually_ge_atTop (|C| * (d.s + 1)), R.tendsto_fst_primesFilter.eventually d.T.eventually_lam_sq_le_J_rpow,
    R.tendsto_fst_primesFilter.eventually (GrowthScale.tendsto_scale_atTop.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.mem_coefficient_window_iff h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.indexedPrimeFilter, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ Uniform2 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.hundred_le_lam.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def shearedGrading : LatticeModel X R τ where
  𝔏 := d.T.LimitLattice
  val := d.val
  Tight := d.IsFlatAt
  finiteIndex := d.finiteIndex
  val_inv _ _ _ _ hy h := by simp only [val, d.point_to_model_eq_zero_family hy fun β => .inl (h β)]
  corner := d.gridCorner
  val_mem_tight := d.val_mem_tight
  supMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_sup _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').1⟩
  infMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_inf _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').2.1⟩
  tight_zero := d.tight_zero
  rel_bound _ _ := d.rel_bound
  finiteIndex_triangle _ _ := d.finiteIndex_triangle
  supMono _ _ _ := d.supMono
  inf_bound _ _ _ := d.inf_bound
  con _ _ _ := d.localPairing
  hFiniteEstimate u g _ ω γ U K hu hd hz hω _ _ := d.hFiniteEstimate u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  hundred_le_lam := d.hundred_le_lam
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.exists_lattice_expr_representative hx
    obtain ⟨V', hV', h'⟩ := d.exists_lattice_expr_representative hx'
    exact hV ▸ hV' ▸ h.tendsto_rel h'

end Data2

theorem witt_geometry_of_adapted_places {X : ExponentVector} (h : ∀ R : GrowthScale, 0 < R.n → Nonempty (IsAdapted2 X R)) : ModelsExist X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZSpec⟩ := exists_joint_box_law R hτ'
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness hZSpec.1 hZSpec.prime_power_equidistribution
  exact ⟨Data2.shearedGrading ⟨S, hn, hτ', Z, hZSpec, E, hE⟩⟩

end AuxiliaryTheory.CoordinateModels
