/- Reading edition
Shows that admissible shears preserve joint box laws and prime power approximations, then
establishes linearity, orthogonality and valuation properties of the resulting moving
coordinates.
-/

import P.Arithmetic.P.PartialShearsAndPairedLevelWeights
import P.CoordinateModels.W.WittShearsAndWeightedFiltrations

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.G
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open AuxiliaryTheory.CoordinateModels.PairedCoordinateShears2 (tendsto_log_size_div_scale tendsto_const_log_size_div_scale eventually_scaled_size_le_exp log_squared_admissible_budget_zero mul_scale_admissible_budget
  pair_smul_independence_error small_const_smul_of_log_squared_box)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def pairedGrowthScales (R : GrowthScale) (τ : ι → ℝ≥0) : IsPlaneNorm dep → ℕ → ℝ
  | (β, false) => fun i => τ (SignedDigitExpansion.slot β) * R.J i
  | (_, true) => R.logSquaredScale

variable {dep} {R : GrowthScale} {τ : ι → ℝ≥0} {Z : IsPlaneNorm dep → IntegerProcess} {y : ι → IntegerSequence}

theorem admissible_log_width_and_budget_eq (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : IsPlaneNorm dep) :
    R.AdmissibleLogWidth (pairedGrowthScales dep R τ α) ∧ R.budget (pairedGrowthScales dep R τ α) = pairedWeight (fun β => τ (SignedDigitExpansion.slot β)) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mul_scale_admissible_budget (hτ (SignedDigitExpansion.slot β)).1 (hτ (SignedDigitExpansion.slot β)).2, log_squared_admissible_budget_zero]

variable (dep) in
theorem exists_joint_box_law (R : GrowthScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z : IsPlaneNorm dep → IntegerProcess, R.JointBoxLaw Z (pairedGrowthScales dep R τ) := by
  obtain ⟨Z, hZProp, -⟩ := GrowthScale.exists_independent_box_extension (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (admissible_log_width_and_budget_eq (dep := dep) (R := R) hτ α).1
  exact ⟨Z, hZProp⟩

theorem int_family_admissible (hτ : ∀ l, 0 < τ l) (y : ι → ℤ) : Admissible3 R τ fun l => (y l : IntegerSequence) := by
  refine fun l => ⟨GrowthScale.exponential_bound_const _, ?_⟩
  exact (GrowthScale.ultralimit_eq_of_tendsto (tendsto_const_log_size_div_scale (y l))).trans_lt (NNReal.coe_pos.2 (hτ l))

theorem zero_admissible2 (hτ : ∀ l, 0 < τ l) : Admissible3 R τ (0 : ι → IntegerSequence) := int_family_admissible hτ 0

theorem bounded_of_zero_log_growth (hτ : ∀ l, 0 < τ l) {x : ι → IntegerSequence} (h : HasZeroLogGrowth R x) : Admissible3 R τ x :=
  fun l => ⟨(h l).1, (h l).2.trans_lt (NNReal.coe_pos.2 (hτ l))⟩

theorem constant_integer_sequences_admissible (y : ι → ℤ) : HasZeroLogGrowth R fun l => (y l : IntegerSequence) :=
  fun l => ⟨GrowthScale.exponential_bound_const _, GrowthScale.ultralimit_eq_of_tendsto (tendsto_const_log_size_div_scale (y l))⟩

theorem joint_box_law_shear2 (hy : Admissible3 R τ y) {V : IsPlaneNorm dep → IntegerProcess} (h : R.JointBoxLaw V (pairedGrowthScales dep R τ)) (β : SignedDigitExpansion dep) :
    R.JointBoxLaw (TransvectionCancel.shearMatrix (β, false) (β, true) (y (SignedDigitExpansion.slot β)) V) (pairedGrowthScales dep R τ) :=
  TransvectionCancel.nondeg_transvect h (by simp) (eventually_scaled_size_le_exp (tendsto_log_size_div_scale (hy (SignedDigitExpansion.slot β)).1) (hy (SignedDigitExpansion.slot β)).2)

theorem joint_box_law_shear (h : R.JointBoxLaw Z (pairedGrowthScales dep R τ)) (hy : Admissible3 R τ y) : R.JointBoxLaw (survives dep y Z) (pairedGrowthScales dep R τ) :=
  shear_induction (P := fun V => R.JointBoxLaw V (pairedGrowthScales dep R τ)) h fun _ β hV => joint_box_law_shear2 hy hV β

theorem prime_power_approx_shear {E} (h : R.PrimePowerApproximation Z E) :
    R.PrimePowerApproximation (survives dep y Z) fun p => survives dep (reduceAt p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ModularEquidistribution.tags_map_surjective h (Z' := survives dep y Z) (fun p => shearAddHom2 (reduceAt p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => shear_add_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [shearAddHom2, survives, reduceAt]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

variable (dep) in
def survivingWeightValue (Z : IsPlaneNorm dep → IntegerProcess) (y : ι → IntegerSequence) (s t : SignedDigitExpansion dep → ℝ≥0) : W.X := W.K (survives dep y Z) (wt dep s t)

variable (dep) in
def movingGrowthVector (τ : ι → ℝ≥0) (Z : IsPlaneNorm dep → IntegerProcess) (y : ι → IntegerSequence) : W.X := survivingWeightValue dep W Z y (fun β => τ (SignedDigitExpansion.slot β)) 0

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.JointBoxLaw Z (pairedGrowthScales dep R τ))
  (hy : Admissible3 R τ y)
include hn hd hτ h

section
include hy

theorem weighted_point_add (s s' t t' : SignedDigitExpansion dep → ℝ≥0) :
    survivingWeightValue dep W Z y (s + s') (t + t') = survivingWeightValue dep W Z y s t ⊞ survivingWeightValue dep W Z y s' t' := by
  rw [survivingWeightValue, wt_add, W.toHeightModel.combination_add (.of_joint_box_law (joint_box_law_shear h hy)), survivingWeightValue, survivingWeightValue]

theorem weighted_point_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion dep → ℝ≥0) : survivingWeightValue dep W Z y (ξ • s) (ξ • t) = ξ • survivingWeightValue dep W Z y s t := by
  rw [survivingWeightValue, wt_smul, W.toHeightModel.combination_smul (.of_joint_box_law (joint_box_law_shear h hy)), survivingWeightValue]

theorem weighted_point_eq_zero_iff {s t : SignedDigitExpansion dep → ℝ≥0} : survivingWeightValue dep W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero_iff hd]
  refine ⟨CoordinateModels.PairedCoordinateShears2.eq_zero_of_K_eq_zero W.toHeightModel (.of_joint_box_law (joint_box_law_shear h hy)), fun e => ?_⟩
  rw [survivingWeightValue, e, W.toHeightModel.combination_zero (.of_joint_box_law (joint_box_law_shear h hy))]

theorem weighted_point_eq_zero_family {s t : SignedDigitExpansion dep → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y (SignedDigitExpansion.slot β) = 0) :
    survivingWeightValue dep W Z y s t = survivingWeightValue dep W Z 0 s t := by
  rw [survivingWeightValue, survivingWeightValue, zero_shear_eq_self]
  refine (shear_induction (P := fun V => R.JointBoxLaw V (pairedGrowthScales dep R τ) ∧ W.K V (wt dep s t) = W.K Z (wt dep s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨joint_box_law_shear2 hy hV β, ?_⟩).2
  rw [← e, TransvectionCancel.shearMatrix]
  rcases hst β with le | zero
  · have size := (joint_box_law_shear2 hy hV β).coordinate2 (β, false)
    rw [TransvectionCancel.shearMatrix, Function.update_self] at size
    have := W.combination_update_elementary V (β, false) (β, true) 1 (y (SignedDigitExpansion.slot β)) (wt dep s t) (by simp) (HeightModel.StructuralData.of_joint_box_law hV).1
      hV.prime_power_equidistribution (GrowthScale.exponential_bound_const 1) (hy (SignedDigitExpansion.slot β)).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_apply_false hd, wt_apply_true hd] using tailSum_single_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem degree_eq_gram_witt_filtration (s t : SignedDigitExpansion dep → ℝ≥0) : W.D (survivingWeightValue dep W Z y s t) = pairing2 (survivingWeightValue dep W Z y s t) (movingGrowthVector dep W τ Z y) := by
  rw [movingGrowthVector, survivingWeightValue, survivingWeightValue, wt_eq_block_level_weights hd (fun β => τ (SignedDigitExpansion.slot β)) 0]
  refine W.degree_eq_gram_blockLevelWeights hn (joint_box_law_shear h hy) _ (fun α => (admissible_log_width_and_budget_eq hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_eq_block_level_weights hd]
  exact ite_eq_right hj.ne'

theorem gram_opposite_weights_eq_zero (s t : SignedDigitExpansion dep → ℝ≥0) : pairing2 (survivingWeightValue dep W Z y s 0) (survivingWeightValue dep W Z y 0 t) = 0 := by
  rw [survivingWeightValue, survivingWeightValue, W.toHeightModel.gram_combination_eq_sum (.of_joint_box_law (joint_box_law_shear h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem witt_filtration_top {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hDimPos : 𝔭.depth R = 1) : W.toHeightModel.Top 𝔭 (movingGrowthVector dep W τ Z y) := by
  let e : SignedDigitExpansion dep ↪ IsPlaneNorm dep := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have hBound := HeightModel.StructuralData.of_joint_box_law (joint_box_law_shear h hy)
  have off : ∀ p : IsPlaneNorm dep × Fin R.n, p.1 ∉ Set.range e → wt dep (fun β => τ (SignedDigitExpansion.slot β)) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [movingGrowthVector, survivingWeightValue, W.combination_comp_embedding _ e _ hBound.1 hBound.2 off, wt_eq_block_level_weights hd]
  exact W.top_of_blockLevelWeights hn hWithinBounds3 hDimPos ((joint_box_law_shear h hy).comp e) (depthIndex hd) (t := fun β => τ (SignedDigitExpansion.slot β))
    fun β => ⟨(hτ (SignedDigitExpansion.slot β)).1, (admissible_log_width_and_budget_eq hτ (β, false)).2.symm⟩

omit hτ in
theorem weighted_points_pairing_box_lower {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hDimPos : 0 < 𝔭.depth R) (s s' t t' : SignedDigitExpansion dep → ℝ≥0) :
    W.toHeightModel.PairingBoxLowerBound 𝔭 (survivingWeightValue dep W Z y s t) (survivingWeightValue dep W Z y s' t') :=
  W.toHeightModel.ray_compatible_of_defect_vanishes hWithinBounds3 (.of_joint_box_law (joint_box_law_shear h hy))
    (W.flat_univ_of_depth_pos hn hWithinBounds3 hDimPos _ _ (joint_box_law_shear h hy) fun _ => trivial) _ _

theorem finite_valuation_slot_six_eq_zero_family {ϖ : ι} (h1 : dep ϖ = 1) {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hdu : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ ϖ) (e : y ϖ = constantLift u) {s : SignedDigitExpansion dep → ℝ≥0}
    (hs : ∀ β, s β = if SignedDigitExpansion.slot β = ϖ then 1 else 0) :
    W.ν (.fin u) (survivingWeightValue dep W Z y s 0) = W.ν (.fin u) (survivingWeightValue dep W Z 0 s 0) := by
  have small : R.Small2 (Z (depthOneCoord ϖ h1, true)) := by simpa using small_const_smul_of_log_squared_box (h.coordinate2 (depthOneCoord ϖ h1, true)) 1
  have indep := pair_smul_independence_error h (α := (depthOneCoord ϖ h1, false)) (γ := (depthOneCoord ϖ h1, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.nu_fin_levelPoint_add_eq hu hdu (o := depthIndex hd (depthOneCoord ϖ h1)) rfl (h.coordinate2 (depthOneCoord ϖ h1, false))
    (h2.trans_eq (admissible_log_width_and_budget_eq hτ (depthOneCoord ϖ h1, false)).2.symm) (h.1 (depthOneCoord ϖ h1, true)) indep small
  rw [survivingWeightValue, survivingWeightValue, zero_shear_eq_self, wt_of_depth_one_slot_indicator hd h1 hs, W.toHeightModel.combination_single_block (.of_joint_box_law (joint_box_law_shear h hy)),
    W.toHeightModel.combination_single_block (.of_joint_box_law h)]
  rw [← e] at this
  exact this

end

theorem nu_inf_levelPoint_add_eq (hs : W.toHeightModel.InfiniteDepthScaling) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) (hdu : (Place2.inf u).depth R = 1)
    (hy : HasZeroLogGrowth R y) : W.ν (.inf u) (movingGrowthVector dep W τ Z y) = W.ν (.inf u) (movingGrowthVector dep W τ Z 0) := by
  have hy' : Admissible3 R τ y := bounded_of_zero_log_growth (fun l => (hτ l).1) hy
  rw [movingGrowthVector, movingGrowthVector, survivingWeightValue, survivingWeightValue, zero_shear_eq_self]
  set w := wt dep (n := R.n) (fun β : SignedDigitExpansion dep => τ (SignedDigitExpansion.slot β)) 0 with hw
  refine (shear_induction (P := fun V => R.JointBoxLaw V (pairedGrowthScales dep R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨joint_box_law_shear2 hy' hV β, ?_⟩).2
  have one := W.nu_inf_levelPoint_add_eq hn hs hu hdu (depthIndex hd β) (hV.coordinate2 (β, false)) (hτ (SignedDigitExpansion.slot β)).1
    (admissible_log_width_and_budget_eq hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y (SignedDigitExpansion.slot β) i * ·))
    (pair_smul_independence_error hV (γ := (β, true)) (by simp) (y (SignedDigitExpansion.slot β)))
    (small_smul_of_log_budget_eq_zero (hV.coordinate2 (β, true)) (hy (SignedDigitExpansion.slot β)).1 (hy (SignedDigitExpansion.slot β)).2)
  have all := W.toHeightModel.dist_proj_update_sq_le hu (W.flat_univ_of_depth_pos hn hu (hdu ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (joint_box_law_shear2 hy' hV β) w (wt_apply_false hd _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, TransvectionCancel.shearMatrix]
  simpa using all

end ArithmeticCore.G
