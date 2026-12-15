/- Reading edition
Constructs dyadic associated graded operators and submodules, defines their limiting
relations, and proves compatibility with multiplication, functional calculus, unit actions
and filtration bounds.
-/

module

public import P.CoordinateModels.F.FunctionalCalculusForGradings
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.CoordinateModels.A.AssociatedGradedDimensionAndRank
import P.CoordinateModels.C.CountableRangeFunctionInduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace GradingRep
variable (m : GradingRep M)
def dyadicGrading (k : ℕ) : IntegerGrading M := (m.exists_grading_of_opposite two_ne_zero k).choose
def gradedOperator (k : ℕ) (φ : Compatibility M) : Compatibility M := ((m.dyadicGrading k).exists_compatible_realization fun i => (m.dyadicGrading k).π i * φ).choose
def gradedSubmodule2 (k : ℕ) (S : M.Sub Unit) : M.Sub Unit := ⨆ i, (S ⊓ (m.dyadicGrading k).upperTail i).mapEnd ((m.dyadicGrading k).π i)
def HasGradedOperatorLimit (φ φ₀ : Compatibility M) : Prop :=
  (∀ a, Stab φ (m.up.step a)) ∧ Tendsto (fun k => FiniteRankModel.growthRate (m.gradedOperator k φ - φ₀)) atTop (𝓝 0)
def HasGradedFiltrationLimit (x x₀ : M.F) : Prop :=
  ∀ a, Tendsto (fun k => ValuedLattice.dist2 (m.gradedSubmodule2 k (x.step a)) (x₀.step a)) atTop (𝓝 0)

variable {m} {φ ψ φ₀ psiLimit2 : Compatibility M} {x y x₀ y₀ : M.F} {S T : M.Sub Unit} {k : ℕ} {c : ℝ}

private theorem dyadic_grading_proj (m : GradingRep M) (k : ℕ) (i : ℤ) : (m.dyadicGrading k).π i = m.prob 2 k i :=
  (m.exists_grading_of_opposite two_ne_zero k).choose_spec.1 i
private theorem dyadic_grading_upper_tail (m : GradingRep M) (k : ℕ) (i : ℤ) : (m.dyadicGrading k).upperTail i = m.up.step (i / 2 ^ k) := by
  simpa [dyadicGrading] using (m.exists_grading_of_opposite two_ne_zero k).choose_spec.2.2.1 i
private theorem dyadic_grading_lower_tail_le (m : GradingRep M) (k : ℕ) (i : ℤ) : (m.dyadicGrading k).lowerTail i ≤ m.down2.step (-(i / 2 ^ k)) := by
  have lt : (m.dyadicGrading k).lowerTail i = _ := (m.exists_grading_of_opposite two_ne_zero k).choose_spec.2.2.2 i
  exact lt.trans_le (iSup₂_le fun b hb => m.down2.anti (by simpa using hb.le))
private theorem stab_upper_tail (h : ∀ a, Stab φ (m.up.step a)) (k : ℕ) (i : ℤ) : Stab φ ((m.dyadicGrading k).upperTail i) :=
  dyadic_grading_upper_tail m k i ▸ h _
private theorem stab_dyadic_proj_of_cell_split (h : m.IsCellSplit S) (k : ℕ) (i : ℤ) : Stab ((m.dyadicGrading k).π i) S := dyadic_grading_proj m k i ▸ stab_diagonal h _
private theorem graded_operator_eq_integer_graded (m : GradingRep M) (k : ℕ) (φ : Compatibility M) : m.gradedOperator k φ = MeasurableFunctionalCalculus.gradedOperator (m.dyadicGrading k) φ := rfl
private theorem graded_submodule_eq_integer_graded (m : GradingRep M) (k : ℕ) (S : M.Sub Unit) : m.gradedSubmodule2 k S = MeasurableFunctionalCalculus.gradedSubmodule2 (m.dyadicGrading k) S := rfl

theorem graded_submodule_mono (h : S ≤ T) : m.gradedSubmodule2 k S ≤ m.gradedSubmodule2 k T := MeasurableFunctionalCalculus.graded_submodule_mono (m.dyadicGrading k) h
theorem dim_graded_submodule (S : M.Sub Unit) : FiniteRankModel.size2 (m.gradedSubmodule2 k S) = FiniteRankModel.size2 S := MeasurableFunctionalCalculus.dim_graded_submodule (m.dyadicGrading k) S
theorem graded_submodule_eq_of_cell_split (h : m.IsCellSplit S) : m.gradedSubmodule2 k S = S := MeasurableFunctionalCalculus.graded_submodule_eq_of_cell_split (stab_dyadic_proj_of_cell_split h k)
theorem graded_operator_mul (h : ∀ a, Stab φ (m.up.step a)) (h' : ∀ a, Stab ψ (m.up.step a)) :
    m.gradedOperator k (φ * ψ) = m.gradedOperator k φ * m.gradedOperator k ψ := MeasurableFunctionalCalculus.graded_operator_mul (stab_upper_tail h k) (stab_upper_tail h' k)
theorem map_graded_submodule_le (h : ∀ a, Stab φ (m.up.step a)) (S : M.Sub Unit) :
    (m.gradedSubmodule2 k S).mapEnd (m.gradedOperator k φ) ≤ m.gradedSubmodule2 k (S.mapEnd φ) := MeasurableFunctionalCalculus.map_graded_submodule_le (stab_upper_tail h k) S

theorem HasGradedOperatorLimit.one2 : m.HasGradedOperatorLimit 1 1 :=
  ⟨fun _ => Stab.one2 _, by simp [graded_operator_eq_integer_graded, MeasurableFunctionalCalculus.blockDiagonal_one2, FiniteRankModel.rank_eq_zero_iff2.2 rfl]⟩

private theorem HasGradedOperatorLimit.topPath : m.HasGradedOperatorLimit 0 0 :=
  ⟨fun _ => Stab.topPath _, by simp [graded_operator_eq_integer_graded, MeasurableFunctionalCalculus.blockDiagonal_zero2, FiniteRankModel.rank_eq_zero_iff2.2 rfl]⟩

theorem HasGradedOperatorLimit.mul (h : m.HasGradedOperatorLimit φ φ₀) (h' : m.HasGradedOperatorLimit ψ psiLimit2) : m.HasGradedOperatorLimit (φ * ψ) (φ₀ * psiLimit2) := by
  refine ⟨fun a => (h.1 a).mul (h'.1 a), squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  have split : m.gradedOperator k φ * m.gradedOperator k ψ - φ₀ * psiLimit2 = (m.gradedOperator k φ - φ₀) * m.gradedOperator k ψ + φ₀ * (m.gradedOperator k ψ - psiLimit2) := by
    noncomm_ring
  rw [graded_operator_mul h.1 h'.1, split]
  exact (FiniteRankModel.rank_add_le _ _).trans (add_le_add (FiniteRankModel.rank_mul_le_both _ _).1 (FiniteRankModel.rank_mul_le_both _ _).2)

private theorem HasGradedOperatorLimit.add (h : m.HasGradedOperatorLimit φ φ₀) (h' : m.HasGradedOperatorLimit ψ psiLimit2) : m.HasGradedOperatorLimit (φ + ψ) (φ₀ + psiLimit2) := by
  refine ⟨fun a => (h.1 a).add (h'.1 a), squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _) (fun k => ?_)
    (by simpa using h.2.add h'.2)⟩
  rw [graded_operator_eq_integer_graded, MeasurableFunctionalCalculus.blockDiagonal_add2, add_sub_add_comm]
  exact FiniteRankModel.rank_add_le _ _

private theorem HasGradedOperatorLimit.smul (c : K) (h : m.HasGradedOperatorLimit φ φ₀) : m.HasGradedOperatorLimit (c • φ) (c • φ₀) := by
  refine ⟨fun a => (h.1 a).smul c, squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _) (fun k => ?_) h.2⟩
  rw [graded_operator_eq_integer_graded, MeasurableFunctionalCalculus.blockDiagonal_smul2, ← smul_sub]
  exact MeasurableFunctionalCalculus.rank_smul_le _ _

private theorem HasGradedOperatorLimit.of_tendsto {a a₀ : ℕ → Compatibility M} (h : ∀ n, m.HasGradedOperatorLimit (a n) (a₀ n)) (hφ : ∀ b, Stab φ (m.up.step b))
    (lim : Tendsto (fun n => FiniteRankModel.growthRate (a n - φ)) atTop (𝓝 0))
    (hLimitZero : Tendsto (fun n => FiniteRankModel.growthRate (a₀ n - φ₀)) atTop (𝓝 0)) : m.HasGradedOperatorLimit φ φ₀ := by
  refine ⟨hφ, tendsto_order.2 ⟨fun b hb => .of_forall fun _ => hb.trans_le (FiniteRankModel.rank_nonneg _), fun ε hε => ?_⟩⟩
  have hEpsThirdPos : 0 < ε / 3 := by positivity
  obtain ⟨n, h₁, h₂⟩ := ((lim.eventually_lt_const hEpsThirdPos).and (hLimitZero.eventually_lt_const hEpsThirdPos)).exists
  filter_upwards [(h n).2.eventually_lt_const hEpsThirdPos] with k hk
  have small : FiniteRankModel.growthRate (m.gradedOperator k φ - m.gradedOperator k (a n)) ≤ FiniteRankModel.growthRate (a n - φ) := by
    rw [MeasurableFunctionalCalculus.rank_sub_comm, graded_operator_eq_integer_graded, graded_operator_eq_integer_graded, ← MeasurableFunctionalCalculus.blockDiagonal_sub]
    exact MeasurableFunctionalCalculus.rank_blockDiagonal_le (stab_upper_tail (fun b => ((h n).1 b).sub2 (hφ b)) k)
  linarith [MeasurableFunctionalCalculus.growth_rate_sub_triangle (m.gradedOperator k φ) (m.gradedOperator k (a n)) φ₀, MeasurableFunctionalCalculus.growth_rate_sub_triangle (m.gradedOperator k (a n)) (a₀ n) φ₀]

theorem HasGradedFiltrationLimit.of_cancels (h : m.CancelsOnSteps x) : m.HasGradedFiltrationLimit x x := fun a => by
  simpa only [graded_submodule_eq_of_cell_split (h a), ValuedLattice.valDist_self] using tendsto_const_nhds

private theorem graded_step_le_shifted_step (h : m.CancelsOnSteps x₀) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) (k : ℕ) (a : ℝ) :
    m.gradedSubmodule2 k (x.step a) ≤ x₀.step (a - 1 / 2 ^ k) := by
  refine iSup_le fun i => ?_
  have up : x.step a ⊓ (m.dyadicGrading k).upperTail i ≤ (x₀ ⊞₂ m.up).step (a + i / 2 ^ k) := by
    rw [dyadic_grading_upper_tail, ← e]
    exact Filtration2.inf_step_le_box_step_add _ _ _ _
  have keep := stab_dyadic_proj_of_cell_split (m.of_equiv2.compatible_box h m.of_equiv2.compatible_left (a + i / 2 ^ k)) k i
  have down2 := ((m.dyadicGrading k).range_proj_le_lowerTail (lt_add_one i)).trans (dyadic_grading_lower_tail_le m k _)
  refine (le_inf ((SubmoduleModel.Sub.map_end_mono _ up).trans keep) ((endoMap_le_endoRange _ _).trans down2)).trans ?_
  refine (Filtration2.inf_step_le_box_step_add _ _ _ _).trans (le_of_eq ?_)
  rw [m.of_equiv2.box_opposite_cancel h]
  congr 1
  push_cast
  ring

private theorem tendsto_val_step_sub_inv_pow (x : M.F) (a : ℝ) :
    Tendsto (fun k : ℕ => val (x.step (a - 1 / 2 ^ k))) atTop (𝓝 (val (x.step a))) := by
  have hTendsto : Tendsto (fun k : ℕ => a - 1 / 2 ^ k) atTop (𝓝 a) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_sub a
  have anti : Antitone fun k : ℕ => x.step (a - 1 / 2 ^ k) := fun j k h => x.anti (by gcongr; norm_num)
  have inf : ⨅ k : ℕ, x.step (a - 1 / 2 ^ k) = x.step a := by
    refine le_antisymm ?_ (le_iInf fun k => x.anti (sub_le_self _ (by positivity)))
    rw [x.left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨k, hk⟩ := (hTendsto.eventually_const_lt hb).exists
    exact iInf_le_of_le k (x.anti hk.le)
  exact inf ▸ CompleteValuedLattice.tendsto_val_iInf anti

theorem HasGradedFiltrationLimit.of_same_law_and_box (h : m.CancelsOnSteps x₀) (law : x.extendedGroupLaw = x₀.extendedGroupLaw) (e : x ⊞₂ m.up = x₀ ⊞₂ m.up) : m.HasGradedFiltrationLimit x x₀ := by
  intro a
  have lim := ((tendsto_val_step_sub_inv_pow x₀ a).sub_const (val (x₀.step a))).const_mul 2
  rw [sub_self, mul_zero] at lim
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => ?_) lim
  have len : val (m.gradedSubmodule2 k (x.step a)) = val (x₀.step a) :=
    (dim_graded_submodule _).trans (by rw [← FiniteRankModel.val_eq_dim, ← Filtration2.distribution_Ici, law, Filtration2.distribution_Ici])
  have hStepBound := ValuedLattice.valDist_triangle (m.gradedSubmodule2 k (x.step a)) (x₀.step (a - 1 / 2 ^ k)) (x₀.step a)
  rw [ValuedLattice.valDist_of_le (graded_step_le_shifted_step h e k a), ValuedLattice.valDist_comm (x₀.step (a - _)),
    ValuedLattice.valDist_of_le (x₀.anti (sub_le_self a (by positivity))), len] at hStepBound
  linarith

section RealParameters
variable (N : GradingRep M) (a : ℝ)
private theorem countably_measurable_indicator_Ici : CountablyValued ((Set.Ici a).indicator (1 : ℝ → K)) := .indicator3 measurableSet_Ici
private theorem countably_measurable_indicator_Iio : CountablyValued ((Set.Iio a).indicator (1 : ℝ → K)) := .indicator3 measurableSet_Iio

private theorem indicator_Ici_operator_idempotent :
    N.subst_computed_inputs ((Set.Ici a).indicator 1) * N.subst_computed_inputs ((Set.Ici a).indicator 1) = N.subst_computed_inputs ((Set.Ici a).indicator 1) := by
  rw [subst_computed_inputs, ← funCalc_mul (countably_measurable_indicator_Ici a) (countably_measurable_indicator_Ici a), ← Set.inter_indicator_one, Set.inter_self]

private theorem range_compl_indicator_Ici_le_down : endoRange (1 - N.subst_computed_inputs ((Set.Ici a).indicator 1)) ≤ N.down2.step (-a) := by
  have compl : 1 - N.subst_computed_inputs ((Set.Ici a).indicator 1) = N.subst_computed_inputs ((Set.Iio a).indicator 1) := by
    rw [sub_eq_iff_eq_add', subst_computed_inputs, subst_computed_inputs, ← funCalc_add (countably_measurable_indicator_Ici a) (countably_measurable_indicator_Iio a), ← Set.compl_Ici,
      Set.indicator_self_add_compl, funCalc_one]
  rw [compl, ← N.endoRange_calc_Iic, neg_neg, ← Set.inter_eq_right.2 (Set.Iio_subset_Iic_self (a := a)),
    Set.inter_indicator_one, subst_computed_inputs, funCalc_mul (.indicator3 measurableSet_Iic) (countably_measurable_indicator_Iio a)]
  exact endoRange_mul_le_left _ _

private theorem range_compl_indicator_Ici_eq_down (ha : N.up.extendedGroupLaw {a} = 0) :
    endoRange (1 - N.subst_computed_inputs ((Set.Ici a).indicator 1)) = N.down2.step (-a) := by
  refine FiniteRankModel.eq_of_le_of_dim_le (range_compl_indicator_Ici_le_down N a) ?_
  have idem : IsCompl (endoRange _) (endoRange _) := SubmoduleModel.Sub.isCompl_endoMap_one_sub (indicator_Ici_operator_idempotent N a)
  have add := FiniteRankModel.dim_add_eq_mass_of_isCompl idem
  rw [endoRange_calc_Ici] at add
  linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (N.of_equiv2.isCompl_step_of_no_atom ha)]
end RealParameters

private theorem HasGradedOperatorLimit.indicator_Ici_of_no_atom {N N₀ : GradingRep M} (h : N.CancelsOnSteps m.up) (up : m.HasGradedFiltrationLimit N.up N₀.up) (down2 : m.HasGradedFiltrationLimit N.down2 N₀.down2)
    {a : ℝ} (ha : N₀.up.extendedGroupLaw {a} = 0) :
    m.HasGradedOperatorLimit (N.subst_computed_inputs ((Set.Ici a).indicator 1)) (N₀.subst_computed_inputs ((Set.Ici a).indicator 1)) := by
  have hIndicator := fun b => stab_diagonal (h b) ((Set.Ici a).indicator (1 : ℝ → K))
  refine ⟨hIndicator, squeeze_zero (fun _ => FiniteRankModel.rank_nonneg _) (fun k => ?_) (by simpa using (up a).add (down2 (-a)))⟩
  refine (MeasurableFunctionalCalculus.rank_sub_idem_le_rel_add_rel (indicator_Ici_operator_idempotent N₀ a) _).trans (add_le_add ?_ ?_)
  · rw [endoRange_calc_Ici, ← N.endoRange_calc_Ici]
    exact (ValuedLattice.rel_mono_left (MeasurableFunctionalCalculus.range_blockDiagonal_le_graded (stab_upper_tail hIndicator k)) _).trans (MeasurableFunctionalCalculus.rel_le_dist4 _ _)
  · rw [range_compl_indicator_Ici_eq_down N₀ a ha, graded_operator_eq_integer_graded, ← MeasurableFunctionalCalculus.blockDiagonal_one2 (m.dyadicGrading k), ← MeasurableFunctionalCalculus.blockDiagonal_sub]
    refine (ValuedLattice.rel_mono_left ?_ _).trans (MeasurableFunctionalCalculus.rel_le_dist4 _ _)
    exact (MeasurableFunctionalCalculus.range_blockDiagonal_le_graded (stab_upper_tail (fun b => (Stab.one2 _).sub2 (hIndicator b)) k)).trans
      (graded_submodule_mono (range_compl_indicator_Ici_le_down N a))

theorem HasGradedOperatorLimit.subst_computed_inputs {N N₀ : GradingRep M} (h : N.CancelsOnSteps m.up) (up : m.HasGradedFiltrationLimit N.up N₀.up) (down2 : m.HasGradedFiltrationLimit N.down2 N₀.down2) (f : ℝ → K) :
    m.HasGradedOperatorLimit (N.subst_computed_inputs f) (N₀.subst_computed_inputs f) := by
  by_cases hf : CountablyValued f
  · have closed : MeasurableFunctionalCalculus.Closed2 fun f : ℝ → K => m.HasGradedOperatorLimit (funCalc N.gradedFamily f) (funCalc N₀.gradedFamily f) :=
      { one := by simpa only [funCalc_one] using HasGradedOperatorLimit.one2
        add := fun f g hf hg p q => by simpa only [funCalc_add hf hg] using p.add q
        mul := fun f g hf hg p q => by simpa only [funCalc_mul hf hg] using p.mul q
        smul := fun c f hf p => by simpa only [funCalc_smul c hf] using p.smul c
        lim := fun f g hf hg p lim => HasGradedOperatorLimit.of_tendsto p (fun b => stab_diagonal (h b) f)
          (MeasurableFunctionalCalculus.rank_sub_tendsto_of_eventually_eq _ hf hg lim) (MeasurableFunctionalCalculus.rank_sub_tendsto_of_eventually_eq _ hf hg lim) }
    have atoms : {a : ℝ | 0 < N₀.up.extendedGroupLaw {a}}.Countable := Measure.countable_meas_level_set_pos measurable_id
    exact closed.all_of_dense_Ici (atoms.dense_compl ℝ) (fun a ha => HasGradedOperatorLimit.indicator_Ici_of_no_atom h up down2 (by simpa using ha)) hf
  · have zero : ∀ n : GradingRep M, n.subst_computed_inputs f = 0 := fun n => (exists_functional_calculus n.gradedFamily).choose_spec.2.2.2.2 f hf
    rw [zero, zero]
    exact HasGradedOperatorLimit.topPath

private theorem HasGradedOperatorLimit.tendsto_graded_image_dist (h : m.HasGradedOperatorLimit φ φ₀) {S₀ : M.Sub Unit}
    (hS : Tendsto (fun k => ValuedLattice.dist2 (m.gradedSubmodule2 k S) S₀) atTop (𝓝 0)) :
    Tendsto (fun k => ValuedLattice.dist2 (L := M.Sub Unit) ((m.gradedSubmodule2 k S).mapEnd (m.gradedOperator k φ)) (S₀.mapEnd φ₀)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => ValuedLattice.valDist_nonneg _ _) (fun k => ?_) (by simpa using (h.2.const_mul 2).add hS)
  refine (ValuedLattice.valDist_triangle _ ((m.gradedSubmodule2 k S).mapEnd φ₀) _).trans (add_le_add ?_ (MeasurableFunctionalCalculus.dist_images_le_rank_sub _ _ _))
  simpa using FiniteRankModel.dist_images_le_rank_sub (m.gradedOperator k φ) φ₀ (m.gradedSubmodule2 k S)

theorem HasGradedFiltrationLimit.scaleParameter {u u₀ : (Compatibility M)ˣ} (h : m.HasGradedOperatorLimit u.1 u₀.1) (h' : m.HasGradedOperatorLimit u⁻¹.1 u₀⁻¹.1) (hx : m.HasGradedFiltrationLimit x x₀) :
    m.HasGradedFiltrationLimit (unitAction2 u • x) (unitAction2 u₀ • x₀) := fun a =>
  (h.tendsto_graded_image_dist (hx a)).congr fun k => by
    rw [unitAction_step2, unitAction_step2, graded_submodule_eq_integer_graded, graded_submodule_eq_integer_graded, graded_operator_eq_integer_graded,
      MeasurableFunctionalCalculus.associatedGraded_map_unit (stab_upper_tail h.1 k) (stab_upper_tail h'.1 k)]

theorem is_eigen_of_graded_limits (h : m.HasGradedOperatorLimit φ φ₀) (hx : m.HasGradedFiltrationLimit x x₀) (hy : m.HasGradedFiltrationLimit y y₀) (s : IsEigen φ x y c) :
    IsEigen φ₀ x₀ y₀ c := fun a =>
  ValuedLattice.le_of_tendsto_of_le (h.tendsto_graded_image_dist (hx a)) (hy (a - c))
    (.of_forall fun _ => (map_graded_submodule_le h.1 _).trans (graded_submodule_mono (s a)))

theorem controlled_approx_of_graded_limits (hx : m.HasGradedFiltrationLimit x x₀) (hy : m.HasGradedFiltrationLimit y y₀) (s : ControlledApprox x y c) : ControlledApprox x₀ y₀ c :=
  ⟨fun a => ValuedLattice.le_of_tendsto_of_le (hx a) (hy (a - c)) (.of_forall fun _ => graded_submodule_mono (s.1 a)),
    fun a => ValuedLattice.le_of_tendsto_of_le (hy a) (hx (a - c)) (.of_forall fun _ => graded_submodule_mono (s.2 a))⟩
end GradingRep

end AuxiliaryTheory.CoordinateModels
