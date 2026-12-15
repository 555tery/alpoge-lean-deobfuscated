/- Reading edition
Constructs integer processes with prescribed box laws, proves stability under admissible
shears, and derives pairing and valuation identities for weighted filtrations.
-/

module

public import P.Auxiliary.H.HeightModelRaysAndLevelInvariance
public import P.CoordinateModels.P.PrimeLatticeDistanceConstraints
import P.CoordinateModels.P.PairedShearsAndLogarithmicBudgets

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm PairedCoordinateShears2

def branchGrowthSequence (R : GrowthScale) (τ : Fin 7 → ℝ≥0) : IsPlaneNorm R.n → ℕ → ℝ
  | (β, false) => fun i => τ β.slot * R.J i
  | (_, true) => R.logSquaredScale

variable {R : GrowthScale} {τ : Fin 7 → ℝ≥0} {Z : IsPlaneNorm R.n → IntegerProcess} {y : CoordinateFamily IntegerSequence}

private theorem weight_scale_bounds_and_budget (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (α : IsPlaneNorm R.n) :
    R.AdmissibleLogWidth (branchGrowthSequence R τ α) ∧ R.budget (branchGrowthSequence R τ α) = representativeOrZero (fun β => τ β.slot) 0 α := by
  obtain ⟨β, _ | _⟩ := α
  exacts [mul_scale_admissible_budget (hτ β.slot).1 (hτ β.slot).2, log_squared_admissible_budget_zero]

theorem exists_joint_box_law (R : GrowthScale) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) : ∃ Z, R.JointBoxLaw Z (branchGrowthSequence R τ) := by
  obtain ⟨Z, hZProp, -⟩ := GrowthScale.exists_independent_box_extension (Z := fun e : Empty => e.elim) (fun e => e.elim)
    fun α => (weight_scale_bounds_and_budget hτ α).1
  exact ⟨Z, hZProp⟩

theorem int_family_admissible (hτ : ∀ l, 0 < τ l) (y : CoordinateFamily ℤ) : IsAdmissibleExtension R τ fun l => (y l : IntegerSequence) := by
  refine fun l => ⟨GrowthScale.exponential_bound_const _, ?_⟩
  exact (GrowthScale.ultralimit_eq_of_tendsto (tendsto_const_log_size_div_scale (y l))).trans_lt (hτ l)

theorem zero_admissible2 (hτ : ∀ l, 0 < τ l) : IsAdmissibleExtension R τ 0 := int_family_admissible hτ 0

private theorem joint_box_law_single_shear (hy : IsAdmissibleExtension R τ y) {V : IsPlaneNorm R.n → IntegerProcess} (h : R.JointBoxLaw V (branchGrowthSequence R τ)) (β : SignedDigitExpansion R.n) :
    R.JointBoxLaw (TransvectionCancel.shearMatrix (β, false) (β, true) (y β.slot) V) (branchGrowthSequence R τ) :=
  TransvectionCancel.nondeg_transvect h (by simp) (eventually_scaled_size_le_exp (tendsto_log_size_div_scale (hy β.slot).1) (hy β.slot).2)

theorem joint_box_law_shear (h : R.JointBoxLaw Z (branchGrowthSequence R τ)) (hy : IsAdmissibleExtension R τ y) : R.JointBoxLaw (survives y Z) (branchGrowthSequence R τ) :=
  shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ)) h fun _ β hV => joint_box_law_single_shear hy hV β

theorem prime_power_approx_shear {E} (h : R.PrimePowerApproximation Z E) : R.PrimePowerApproximation (survives y Z) fun p => survives (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y) (E p) := by
  have := ModularEquidistribution.tags_map_surjective h (Z' := survives y Z) (fun p => shearAddHom (upper_companion p.1 ((p.2 : ℕ) ^ R.n) y))
    (Eventually.of_forall fun _ => shear_add_hom_surjective _) fun p ω => by
      funext ⟨β, b⟩
      cases b <;> simp [shearAddHom, survives, upper_companion]
  convert this using 1
  funext p ⟨β, b⟩ ω
  cases b <;> rfl

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

def weightedWittPoint (Z : IsPlaneNorm R.n → IntegerProcess) (y : CoordinateFamily IntegerSequence) (s t : SignedDigitExpansion R.n → ℝ≥0) : W.X := W.K (survives y Z) (wt s t)

def wittFiltration (τ : Fin 7 → ℝ≥0) (Z : IsPlaneNorm R.n → IntegerProcess) (y : CoordinateFamily IntegerSequence) : W.X := weightedWittPoint W Z y (fun β => τ β.slot) 0

variable {W} (hn : 0 < R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2) (h : R.JointBoxLaw Z (branchGrowthSequence R τ)) (hy : IsAdmissibleExtension R τ y)
include hn hτ h

section
include hy

theorem weighted_point_add (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) : weightedWittPoint W Z y (s + s') (t + t') = weightedWittPoint W Z y s t ⊞ weightedWittPoint W Z y s' t' := by
  rw [weightedWittPoint, wt_add, W.toHeightModel.combination_add (.of_joint_box_law (joint_box_law_shear h hy)), weightedWittPoint, weightedWittPoint]

theorem weighted_point_smul (ξ : ℝ≥0) (s t : SignedDigitExpansion R.n → ℝ≥0) : weightedWittPoint W Z y (ξ • s) (ξ • t) = ξ • weightedWittPoint W Z y s t := by
  rw [weightedWittPoint, wt_smul, W.toHeightModel.combination_smul (.of_joint_box_law (joint_box_law_shear h hy)), weightedWittPoint]

theorem weighted_point_eq_zero_iff {s t : SignedDigitExpansion R.n → ℝ≥0} : weightedWittPoint W Z y s t = 0 ↔ s = 0 ∧ t = 0 := by
  rw [← wt_eq_zero_iff hn]
  refine ⟨eq_zero_of_K_eq_zero W.toHeightModel (.of_joint_box_law (joint_box_law_shear h hy)), fun e => ?_⟩
  rw [weightedWittPoint, e, W.toHeightModel.combination_zero (.of_joint_box_law (joint_box_law_shear h hy))]

theorem weighted_point_eq_zero_family {s t : SignedDigitExpansion R.n → ℝ≥0} (hst : ∀ β, s β ≤ t β ∨ y β.slot = 0) : weightedWittPoint W Z y s t = weightedWittPoint W Z 0 s t := by
  rw [weightedWittPoint, weightedWittPoint, zero_shear_eq_self]
  refine (shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ) ∧ W.K V (wt s t) = W.K Z (wt s t)) ⟨h, rfl⟩
    fun V β ⟨hV, e⟩ => ⟨joint_box_law_single_shear hy hV β, ?_⟩).2
  rw [← e, TransvectionCancel.shearMatrix]
  rcases hst β with le | zero
  · have size := (joint_box_law_single_shear hy hV β).coordinate2 (β, false)
    rw [TransvectionCancel.shearMatrix, Function.update_self] at size
    have := W.combination_update_elementary V (β, false) (β, true) 1 (y β.slot) (wt s t) (by simp) (HeightModel.StructuralData.of_joint_box_law hV).1 hV.prime_power_equidistribution
      (GrowthScale.exponential_bound_const 1) (hy β.slot).1 (by simp) ⟨_, by rwa [one_smul]⟩ fun l => by
        simpa only [wt_apply_false hn, wt_apply_true hn] using tailSum_single_mono _ le l
    rwa [one_smul] at this
  · rw [zero, zero_smul, add_zero, Function.update_eq_self]

theorem degree_eq_gram_witt_filtration (s t : SignedDigitExpansion R.n → ℝ≥0) : W.D (weightedWittPoint W Z y s t) = pairing2 (weightedWittPoint W Z y s t) (wittFiltration W τ Z y) := by
  rw [wittFiltration, weightedWittPoint, weightedWittPoint, wt_eq_block_level_weights hn (fun β => τ β.slot) 0]
  refine W.degree_eq_gram_blockLevelWeights hn (joint_box_law_shear h hy) _ (fun α => (weight_scale_bounds_and_budget hτ α).2.symm) fun α j hj => .inl ?_
  rw [wt_eq_block_level_weights hn]
  exact ite_eq_right hj.ne'

theorem gram_opposite_weights_eq_zero (s t : SignedDigitExpansion R.n → ℝ≥0) : pairing2 (weightedWittPoint W Z y s 0) (weightedWittPoint W Z y 0 t) = 0 := by
  rw [weightedWittPoint, weightedWittPoint, W.toHeightModel.gram_combination_eq_sum (.of_joint_box_law (joint_box_law_shear h hy))]
  refine Finset.sum_eq_zero fun ⟨β, b⟩ _ => ?_
  cases b <;> simp [wt]

theorem witt_filtration_top {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 𝔭.depth R = 1) : W.toHeightModel.Top 𝔭 (wittFiltration W τ Z y) := by
  let e : SignedDigitExpansion R.n ↪ IsPlaneNorm R.n := ⟨fun β => (β, false), fun _ _ e => congrArg Prod.fst e⟩
  have hDecomp := HeightModel.StructuralData.of_joint_box_law (joint_box_law_shear h hy)
  have off : ∀ p, p.1 ∉ Set.range e → wt (fun β => τ β.slot) 0 p = 0 := by
    rintro ⟨⟨β, _ | _⟩, j⟩ hp
    · exact absurd ⟨β, rfl⟩ hp
    · simp [wt]
  rw [wittFiltration, weightedWittPoint, W.combination_comp_embedding _ e _ hDecomp.1 hDecomp.2 off, wt_eq_block_level_weights hn]
  exact W.top_of_blockLevelWeights hn hWithinBounds3 hd ((joint_box_law_shear h hy).comp e) (ord2 hn) (t := fun β => τ β.slot)
    fun β => ⟨(hτ β.slot).1, (weight_scale_bounds_and_budget hτ (β, false)).2.symm⟩

omit hτ in
theorem weighted_points_pairing_box_lower {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (s s' t t' : SignedDigitExpansion R.n → ℝ≥0) :
    W.toHeightModel.PairingBoxLowerBound 𝔭 (weightedWittPoint W Z y s t) (weightedWittPoint W Z y s' t') :=
  W.toHeightModel.ray_compatible_of_defect_vanishes hWithinBounds3 (.of_joint_box_law (joint_box_law_shear h hy))
    (W.flat_univ_of_depth_pos hn hWithinBounds3 hd _ _ (joint_box_law_shear h hy) fun _ => trivial) _ _

theorem finite_valuation_slot_six_eq_zero_family {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (hd : 0 < (Place2.fin u).depth R)
    (h2 : 2 * (Place2.fin u).depth R < τ 6) (e : y 6 = constantLift u) {s : SignedDigitExpansion R.n → ℝ≥0}
    (hs : ∀ β, s β = if SignedDigitExpansion.slot β = 6 then 1 else 0) :
    W.ν (.fin u) (weightedWittPoint W Z y s 0) = W.ν (.fin u) (weightedWittPoint W Z 0 s 0) := by
  have small : R.Small2 (Z (none, true)) := by simpa using small_const_smul_of_log_squared_box (h.coordinate2 (none, true)) 1
  have indep := pair_smul_independence_error h (α := (none, false)) (γ := (none, true)) (by simp) 1
  rw [one_smul] at indep
  have := W.nu_fin_levelPoint_add_eq hu hd (o := ord2 hn none) rfl (h.coordinate2 (none, false))
    (h2.trans_eq (weight_scale_bounds_and_budget hτ (none, false)).2.symm) (h.1 (none, true)) indep small
  rw [weightedWittPoint, weightedWittPoint, zero_shear_eq_self, wt_of_slot_six_indicator hn hs, W.toHeightModel.combination_single_block (.of_joint_box_law (joint_box_law_shear h hy)),
    W.toHeightModel.combination_single_block (.of_joint_box_law h)]
  rw [← e] at this
  exact this

end

theorem inf_valuation_int_family_eq_zero (hs : W.toHeightModel.InfiniteDepthScaling) {u : ℕ → ℕ} (hu : (Place2.inf u).withinBounds R) (hd : (Place2.inf u).depth R = 1)
    (y : CoordinateFamily ℤ) : W.ν (.inf u) (wittFiltration W τ Z fun l => (y l : IntegerSequence)) = W.ν (.inf u) (wittFiltration W τ Z 0) := by
  have hy := int_family_admissible (R := R) (fun l => (hτ l).1) y
  rw [wittFiltration, wittFiltration, weightedWittPoint, weightedWittPoint, zero_shear_eq_self]
  set w := wt (fun β : SignedDigitExpansion R.n => τ β.slot) 0 with hw
  refine (shear_induction (P := fun V => R.JointBoxLaw V (branchGrowthSequence R τ) ∧ W.ν (.inf u) (W.K V w) = W.ν (.inf u) (W.K Z w))
    ⟨h, rfl⟩ fun V β ⟨hV, e⟩ => ⟨joint_box_law_single_shear hy hV β, ?_⟩).2
  have one := W.nu_inf_levelPoint_add_eq hn hs hu hd (ord2 hn β) (hV.coordinate2 (β, false)) (hτ β.slot).1
    (weight_scale_bounds_and_budget hτ (β, false)).2.ge (fun i => (hV.1 (β, true) i).comp (y β.slot * ·))
    (pair_smul_independence_error hV (γ := (β, true)) (by simp) (y β.slot)) (small_const_smul_of_log_squared_box (hV.coordinate2 (β, true)) _)
  have all := W.toHeightModel.dist_proj_update_sq_le hu (W.flat_univ_of_depth_pos hn hu (hd ▸ one_pos)) (fun _ => trivial) (β, false) hV
    (joint_box_law_single_shear hy hV β) w (wt_apply_false hn _ _ β) (dist_eq_zero.2 one.symm).le
  rw [← e, eq_comm, TransvectionCancel.shearMatrix]
  simpa using all

end AuxiliaryTheory.CoordinateModels
