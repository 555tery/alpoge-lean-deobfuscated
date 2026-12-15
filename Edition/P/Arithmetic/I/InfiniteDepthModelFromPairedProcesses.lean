/- Reading edition
Constructs an infinite depth lattice model from adapted data and paired integer processes,
verifying tightness, finite index inequalities and convergence of prime power reductions.
-/

import P.Arithmetic.D.DimensionComparisonAndRuleTransfer
import P.Arithmetic.S.ShearedGrowthCoordinates
import P.CoordinateModels.W.WittLimitLatticeConstruction

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels (LatticeExpression ExponentVector InfiniteDepthScaling IsAdapted2 unitHeightEstimateModel)

namespace InfiniteDepthModelConstruction
open AuxiliaryTheory.CoordinateModels hiding IsAdmissibleExtension StageDatum SignedDigitExpansion IsPlaneNorm survives wt upper_companion LatticeModel Data2 weightedWittPoint wittFiltration branchGrowthSequence stageSubspace o097893 LaurentPoly CoordinateFamily ModelsExist ApproximatesDistance
open EffectiveMixedShimuraModelForm.FinitePlace2 ValuedLattice

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : GrowthScale} {a b c : ℕ → ℕ}

structure PairedProcessLaws (R : GrowthScale) (τ : ι → ℝ≥0) (W : HeightEstimateModel R a b c) (Z : IsPlaneNorm dep → IntegerProcess) : Prop where
  hCoordFamily : R.JointBoxLaw Z (pairedGrowthScales dep R τ)
  joint_box_law_shear : ∀ y, Admissible3 R τ y → R.JointBoxLaw (survives dep y Z) (pairedGrowthScales dep R τ)
  prime_power_approx_shear : ∀ y E, R.PrimePowerApproximation Z E → R.PrimePowerApproximation (survives dep y Z) fun p => survives dep (reduceAt p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  weighted_point_add : ∀ y, Admissible3 R τ y → ∀ s s' t t',
    survivingWeightValue dep W Z y (s + s') (t + t') = survivingWeightValue dep W Z y s t ⊞ survivingWeightValue dep W Z y s' t'
  weighted_point_smul : ∀ y, Admissible3 R τ y → ∀ (ξ : ℝ≥0) s t, survivingWeightValue dep W Z y (ξ • s) (ξ • t) = ξ • survivingWeightValue dep W Z y s t
  weighted_point_eq_zero_iff : ∀ y, Admissible3 R τ y → ∀ s t, survivingWeightValue dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  weighted_point_eq_zero_family : ∀ y, Admissible3 R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (SignedDigitExpansion.slot β) = 0) → survivingWeightValue dep W Z y s t = survivingWeightValue dep W Z 0 s t
  degree_eq_gram_witt_filtration : ∀ y, Admissible3 R τ y → ∀ s t, W.D (survivingWeightValue dep W Z y s t) = pairing2 (survivingWeightValue dep W Z y s t) (movingGrowthVector dep W τ Z y)
  gram_opposite_weights_eq_zero : ∀ y, Admissible3 R τ y → ∀ s t, pairing2 (survivingWeightValue dep W Z y s 0) (survivingWeightValue dep W Z y 0 t) = 0
  witt_filtration_top : ∀ y, Admissible3 R τ y → ∀ 𝔭 : Place2, 𝔭.withinBounds R → 𝔭.depth R = 1 → W.toHeightModel.Top 𝔭 (movingGrowthVector dep W τ Z y)
  weighted_points_pairing_box_lower : ∀ y, Admissible3 R τ y → ∀ 𝔭 : Place2, 𝔭.withinBounds R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toHeightModel.PairingBoxLowerBound 𝔭 (survivingWeightValue dep W Z y s t) (survivingWeightValue dep W Z y s' t')
  finite_valuation_slot_six_eq_zero_family : ∀ y, Admissible3 R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (Place2.fin u).withinBounds R → 0 < (Place2.fin u).depth R →
    2 * (Place2.fin u).depth R < τ l → y l = constantLift u → ∀ s : SignedDigitExpansion dep → ℝ≥0, (∀ β, s β = if SignedDigitExpansion.slot β = l then 1 else 0) →
    W.ν (.fin u) (survivingWeightValue dep W Z y s 0) = W.ν (.fin u) (survivingWeightValue dep W Z 0 s 0)
  nu_inf_levelPoint_add_eq : W.toHeightModel.InfiniteDepthScaling → ∀ u : ℕ → ℕ, (Place2.inf u).withinBounds R → (Place2.inf u).depth R = 1 → ∀ y, HasZeroLogGrowth R y →
    W.ν (.inf u) (movingGrowthVector dep W τ Z y) = W.ν (.inf u) (movingGrowthVector dep W τ Z 0)
end Frames

def PairedProcessExistence : Prop :=
  ∀ (R : GrowthScale) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : IsPlaneNorm dep → IntegerProcess, ∀ {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c), PairedProcessLaws dep R τ W Z

section Setup2
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : GrowthScale}

structure Data2 (X : ExponentVector) (R : GrowthScale) (τ : ι → ℝ≥0) where
  S : IsAdapted2 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : IsPlaneNorm dep → IntegerProcess
  left_supplement_of_base : PairedProcessLaws dep R τ (unitHeightEstimateModel S.toFinitePlace2 hn) Z
  E : ∀ p : ℕ × Nat.Primes, IsPlaneNorm dep → PrimeCoordinates.SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.PrimePowerApproximation Z E

namespace Data2
variable {dep} {X : ExponentVector} {τ : ι → ℝ≥0} (d : Data2 dep X R τ)

abbrev T : FinitePlace2 R := d.S.toFinitePlace2
def s : ℝ := √d.T.κ
def point2 (y : ι → IntegerSequence) (s t : SignedDigitExpansion dep → ℝ≥0) : d.T.X := survivingWeightValue dep (unitHeightEstimateModel d.T d.hn) d.Z y s t
def filtration (y : ι → IntegerSequence) : d.T.X := d.point2 y (fun β => τ (SignedDigitExpansion.slot β)) 0
def val (x : StageDatum dep (ι → IntegerSequence)) : d.T.LimitLattice := (d.T.copyIndex (d.point2 x.y x.s x.t)).step (x.β * d.s)
def IsFlatAt (z : ι → IntegerSequence) : Set d.T.LimitLattice := {U | ∃ V, d.T.weightLevelSet V = U ∧ d.T.IsFlatAt (d.filtration z) V}
def finiteIndex (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.LimitLattice) : ℝ := d.T.residueCount u (g * d.s) (d.T.outputMatrix U) (d.T.outputMatrix U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.numerator p.1)

theorem scale_pos : 0 < d.s := Real.sqrt_pos.2 d.T.growth

include d in
theorem bounded_of_zero_log_growth {y : ι → IntegerSequence} (hy : HasZeroLogGrowth R y) : Admissible3 R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem zero_admissible : Admissible3 R τ 0 := by
  refine fun l => ⟨GrowthScale.exponential_bound_const _, ?_⟩
  have := (GrowthScale.ultralimit_eq_of_tendsto (R := R) (AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2.tendsto_const_log_size_div_scale (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → IntegerSequence} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : Admissible3 R τ y) : d.T.exists_geometric_base_change.Top (P₀ R) (d.filtration y) :=
  d.left_supplement_of_base.witt_filtration_top y hy _ inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2

theorem point_to_model_eq_zero_family (hy : Admissible3 R τ y) {s t : SignedDigitExpansion dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (SignedDigitExpansion.slot β) = 0) :
    d.point2 y s t = d.point2 0 s t :=
  d.left_supplement_of_base.weighted_point_eq_zero_family y hy s t h

theorem point_to_model_add (hy : Admissible3 R τ y) (s s' t t' : SignedDigitExpansion dep → ℝ≥0) :
    d.point2 y (s + s') (t + t') = d.point2 y s t ⊞ d.point2 y s' t' :=
  d.left_supplement_of_base.weighted_point_add y hy s s' t t'

theorem exists_smul_pointToModel_action (hy : Admissible3 R τ y) (ξ : ℝ≥0) (s t : SignedDigitExpansion dep → ℝ≥0) : d.point2 y (ξ • s) (ξ • t) = ξ • d.point2 y s t :=
  d.left_supplement_of_base.weighted_point_smul y hy ξ s t

theorem degree_eq_gram_filtration (hy : Admissible3 R τ y) (s t : SignedDigitExpansion dep → ℝ≥0) : d.T.D (d.point2 y s t) = pairing2 (d.point2 y s t) (d.filtration y) :=
  d.left_supplement_of_base.degree_eq_gram_witt_filtration y hy s t

theorem gram_pointToModel_pair (hy : Admissible3 R τ y) (s t : SignedDigitExpansion dep → ℝ≥0) : pairing2 (d.point2 y s 0) (d.point2 y 0 t) = 0 :=
  d.left_supplement_of_base.gram_opposite_weights_eq_zero y hy s t

theorem upperRay (hy : Admissible3 R τ y) (t : SignedDigitExpansion dep → ℝ≥0) : d.T.exists_geometric_base_change.PairingBoxLowerBound (P₀ R) (d.filtration y) (d.point2 y 0 t) :=
  d.left_supplement_of_base.weighted_points_pairing_box_lower y hy _ inf_u0_withinBounds_and_depth.1 (inf_u0_withinBounds_and_depth.2.symm ▸ one_pos) _ _ _ _

theorem point_to_model_integral_basis_change (hy : Admissible3 R τ y) (s t : SignedDigitExpansion dep → ℝ≥0) :
    d.T.IntegralChangeOfBasis (d.point2 y s t) fun p => d.T.ζ p (survives dep (reduceAt p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.combination_integralChange (fun α => ⟨_, (d.left_supplement_of_base.joint_box_law_shear y hy).coordinate2 α⟩) (d.left_supplement_of_base.prime_power_approx_shear y _ d.hat) _

theorem continuous_val_step {x : StageDatum dep (ι → IntegerSequence)} (hy : Admissible3 R τ x.y) (hx : x.SlotIndex) :
    Continuous fun c => AuxiliaryTheory.val ((d.T.copyIndex (d.point2 x.y x.s x.t)).step c) := by
  refine (d.point_to_model_integral_basis_change hy _ _).continuous_val_step_of_gaussian (fun e => ?_) ?_
  · have := (d.left_supplement_of_base.weighted_point_eq_zero_iff x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.left_supplement_of_base.prime_power_approx_shear x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem val_mem_tight (x : StageDatum dep (ι → IntegerSequence)) (hy : Admissible3 R τ x.y) (hx : x.SlotIndex) : d.val x ∈ d.IsFlatAt x.y := by
  have e : d.T.basePairing (d.point2 x.y x.s x.t) (d.filtration x.y) = d.T.D (d.point2 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.degree_eq_gram_filtration hy _ _).trans_le (d.T.exists_geometric_base_change.gramLe _ _ _ inf_u0_withinBounds_and_depth.1))
  obtain ⟨V, hV, h⟩ := exists_liftStep _ (d.continuous_val_step hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem val_mem_tight_zero (x : StageDatum dep (ι → IntegerSequence)) (hy : HasZeroLogGrowth R x.y) (hx : x.SlotIndex) : d.val x ∈ d.IsFlatAt 0 := by
  have e : d.T.exists_geometric_base_change.ν (P₀ R) (d.filtration x.y) = d.T.exists_geometric_base_change.ν (P₀ R) (d.filtration 0) :=
    d.left_supplement_of_base.nu_inf_levelPoint_add_eq d.T.scale_transfer_props _ inf_u0_withinBounds_and_depth.1 inf_u0_withinBounds_and_depth.2 x.y hy
  have h := d.val_mem_tight x (d.bounded_of_zero_log_growth hy) hx
  simpa only [IsFlatAt, is_flat_at_iff_of_nu_eq e] using h

theorem gridCorner (t : SignedDigitExpansion dep → ℝ≥0) (U : d.T.LimitLattice) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.point2 0 0 0 = 0 := (d.left_supplement_of_base.weighted_point_eq_zero_iff 0 d.zero_admissible 0 0).2 ⟨rfl, rfl⟩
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

theorem supMono (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : Admissible3 R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z, d.finiteIndex u g (U₁ ⊔ U₂) U' ≤ d.finiteIndex u g U₁ U' + d.finiteIndex u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.latticeUltralimit.surj U'
  have := h₁.1.limLocalRel_sup_left_le h₂.1 hu (mul_nonneg hg d.scale_pos.le) V'
  rw [(h₁.sup_inf_and_defect_eq_zero (d.top hz) h₂).2.2, add_zero] at this
  rw [← class_sup, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos.le

theorem inf_bound (U' : d.T.LimitLattice) (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (hz : Admissible3 R τ z) :
    ∀ U₁ ∈ d.IsFlatAt z, ∀ U₂ ∈ d.IsFlatAt z, d.finiteIndex u g U' (U₁ ⊓ U₂) ≤ d.finiteIndex u g U' U₁ + d.finiteIndex u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.latticeUltralimit.surj U'
  have := h₁.1.limLocalRel_inf_right_le h₂.1 hu (mul_nonneg hg d.scale_pos.le) V'
  rw [(h₁.sup_inf_and_defect_eq_zero (d.top hz) h₂).2.2, add_zero] at this
  rw [← class_inf, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, d.finite_index_weight_level_set hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.scale_pos.le

theorem localPairing (s : SignedDigitExpansion dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (Place2.fin u).withinBounds R)
    (hd : 0 < (Place2.fin u).depth R) (h2 : 2 * (Place2.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : Admissible3 R τ z)
    (e : z l = constantLift u) (hs : ∀ b, s b = if SignedDigitExpansion.slot b = l then 1 else 0) :
    d.finiteIndex u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (shifted_rel_nonpos_of_nu_eq (x := d.point2 z s 0) (x' := d.point2 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.scale_pos.le) (d.left_supplement_of_base.finite_valuation_slot_six_eq_zero_family z hz u l hl hu hd h2 e s hs)
    (d.T.class_representative _).le ?_) d.scale_pos.le
  rw [class_representative, ← sub_mul]
  rfl

theorem hFiniteEstimate {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.LimitLattice)
    (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f')))
    (hz : Admissible3 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.IsFlatAt z) (hK : K ∈ d.IsFlatAt 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (SignedDigitExpansion.slot β), γ⟩ ≤ K) :
    (∑ f, (Place2.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.finiteIndex (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.point2 z 0 (fun β => ω (SignedDigitExpansion.slot β)) = d.point2 0 0 fun β => ω (SignedDigitExpansion.slot β) := d.point_to_model_eq_zero_family hz fun _ => .inl zero_le
  have e : (d.filtration z ⊞ d.point2 0 0 (fun β => ω (SignedDigitExpansion.slot β)) : d.T.X) = d.filtration 0 ⊞ d.point2 0 0 fun β => ω (SignedDigitExpansion.slot β) := by
    rw [filtration, filtration, ← d.point_to_model_add d.zero_admissible, ← inv, ← d.point_to_model_add hz]
    exact d.point_to_model_eq_zero_family hz fun β => (hω (SignedDigitExpansion.slot β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.gram_pointToModel_pair d.zero_admissible (fun β => τ (SignedDigitExpansion.slot β)) fun β => ω (SignedDigitExpansion.slot β)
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

theorem exists_lattice_expr_representative {x : LatticeExpression (StageDatum dep (ι → IntegerSequence))} (hx : x.everyAtom fun a => Admissible3 R τ a.y ∧ a.SlotIndex) :
    ∃ V, d.T.weightLevelSet V = x.eval d.val ∧
      d.T.RepresentsReduction V fun p => (x.map (StageDatum.map (reduceAt p.1 _))).eval (stageSubspace (d.T.ζ p) (d.E p) (d.σ p)) := by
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

theorem ex : ∀ᶠ p in R.indexedPrimeFilter, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    PrimeCoordinates.Uniform2 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.hundred_le_lam.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def toInfiniteDepthModel2 : InfiniteDepthModel dep X R τ where
  𝔏 := d.T.LimitLattice
  val := d.val
  Tight := d.IsFlatAt
  finiteIndex := d.finiteIndex
  val_inv _ _ _ _ hy h := by simp only [val, d.point_to_model_eq_zero_family hy fun β => .inl (h β)]
  corner := d.gridCorner
  val_mem_tight := d.val_mem_tight
  val_mem_tight_zero := d.val_mem_tight_zero
  supMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_sup _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').1⟩
  infMemTight _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.class_inf _ _, (h.sup_inf_and_defect_eq_zero (d.top hz) h').2.1⟩
  rel_bound _ _ := d.rel_bound
  finiteIndex_triangle _ _ := d.finiteIndex_triangle
  supMono _ _ _ := d.supMono
  inf_bound _ _ _ := d.inf_bound
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.localPairing s β l hl hu hd h2 hg hz e hs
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
end Setup2

theorem model_of_paired_process_existence (hF : PairedProcessExistence) (X : ExponentVector) : ModelExistenceOfAdapted X := by
  intro h R ι _ _ dep τ hι hCoordinateDependence hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (hCoordinateDependence l).1.trans_le (hCoordinateDependence l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, hDataZ⟩ := hF R dep τ hn hCoordinateDependence hτ
  have F := hDataZ (unitHeightEstimateModel S.toFinitePlace2 hn)
  obtain ⟨E, hE⟩ := GrowthScale.exists_residue_witness F.hCoordFamily.1 F.hCoordFamily.prime_power_equidistribution
  exact ⟨Data2.toInfiniteDepthModel2 ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end InfiniteDepthModelConstruction

theorem paired_process_existence : InfiniteDepthModelConstruction.PairedProcessExistence := by
  intro R ι _ _ dep τ hn hCoordinateDependence hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (hCoordinateDependence l).2
  obtain ⟨Z, hDataZ⟩ := exists_joint_box_law dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { hCoordFamily := hDataZ
      joint_box_law_shear := fun y hy => joint_box_law_shear hDataZ hy
      prime_power_approx_shear := fun y E hE => prime_power_approx_shear hE
      weighted_point_add := fun y hy s s' t t' => weighted_point_add hn hd hτ hDataZ hy s s' t t'
      weighted_point_smul := fun y hy ξ s t => weighted_point_smul hn hd hτ hDataZ hy ξ s t
      weighted_point_eq_zero_iff := fun y hy s t => weighted_point_eq_zero_iff hn hd hτ hDataZ hy
      weighted_point_eq_zero_family := fun y hy s t h => weighted_point_eq_zero_family hn hd hτ hDataZ hy h
      degree_eq_gram_witt_filtration := fun y hy s t => degree_eq_gram_witt_filtration hn hd hτ hDataZ hy s t
      gram_opposite_weights_eq_zero := fun y hy s t => gram_opposite_weights_eq_zero hn hd hτ hDataZ hy s t
      witt_filtration_top := fun y hy 𝔭 hWithinBounds3 hDimPos => witt_filtration_top hn hd hτ hDataZ hy hWithinBounds3 hDimPos
      weighted_points_pairing_box_lower := fun y hy 𝔭 hWithinBounds3 hDimPos s s' t t' => weighted_points_pairing_box_lower hn hd hDataZ hy hWithinBounds3 hDimPos s s' t t'
      finite_valuation_slot_six_eq_zero_family := fun y hy u l hl hu hdu h2 e s hs => finite_valuation_slot_six_eq_zero_family hn hd hτ hDataZ hy hl hu hdu h2 e hs
      nu_inf_levelPoint_add_eq := fun hs u hu hdu y hy => nu_inf_levelPoint_add_eq hn hd hτ hDataZ hs hu hdu hy }

theorem infinite_depth_model_of_adapted (X : ExponentVector) : ModelExistenceOfAdapted X := InfiniteDepthModelConstruction.model_of_paired_process_existence paired_process_existence X

end ArithmeticCore.G
