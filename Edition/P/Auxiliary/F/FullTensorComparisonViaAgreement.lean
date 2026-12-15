/- Reading edition
Combines a tensor restriction with bounds on the cost of extending node agreement to
compare the exposed grades and arithmetic action with the full tensor.
-/

module

public import P.Auxiliary.P.PlanarGrowthTensorRestrictions
public import P.Auxiliary.V.ValuationCostOfExtendingAgreement

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀)

def fullySelectedTensor : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (wt t T T₀ fun _ => univ) (growthFactor t (fun _ => True) (IsSelected univ) fun q z => z (auxNode D q))

def splitPowerCoordinates : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × LabelAssignment t) × (Z₀ → LabelAssignment t) ≃
    CombinedTensorIndex Z₀ W₀ X X₀ t × LabelAssignment t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rat_restricts_tensor_product :
    RatRestricts (tensor2 (tensor2 (maskedGradedTensor T₀ fun _ => True) (act2 t T)) (bigTensor (X :=
        fun (_ : Z₀) _ => CoordinatePair t × SegmentOutputs t) fun _ => int_matrix_ext_of_mod_mul_vec t V ∅))
      (tensor2 (int_matrix_ext_of_mod_mul_vec t V ∅) (fullySelectedTensor t T T₀)) := by
  simp only [maskedGradedTensor, act2, int_matrix_ext_of_mod_mul_vec, fullySelectedTensor, bigTensor_unweightedProductSum,
      tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts ((splitPowerCoordinates t).trans (swapAssignmentsEquiv t fun g b =>
      some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, swapAssignmentsEquiv, swapNodeAssignments, splitPowerCoordinates]
  rintro (v | q)
  · refine Loc.reindex4 (fun x => (Classical.arbitrary _, x.1.2, x.1.1)) fun h _ x => ?_
    simp [gradeCopyFactor, fullBoxFactor, selectedBoxFactor, growthFactor, swapAssignmentsEquiv, splitPowerCoordinates,
        boolIndicator_and, mul_comm]
  refine Loc.reindex4 (fun x : ((Z₀ × W₀) × CoordinatePair t × SegmentOutputs t) × (Z₀ →
      CoordinatePair t × SegmentOutputs t) => (x.2 x.1.1.1, x.1.1,
    Function.update (fun ι => (x.2 ι).1) x.1.1.1 x.1.2.1, x.1.2.2)) fun h _ x => ?_
  simp only [gradeCopyFactor, fullBoxFactor, selectedBoxFactor, growthFactor, gen, singleCoordinateWeight,
      Sum.elim_inr, Equiv.trans_apply, swapAssignmentsEquiv, splitPowerCoordinates,
    Equiv.coe_fn_mk, read_coordinate_swap_fst, Option.elim_some, box_coord_of_inactive t (not_selected_empty q),
        prod_boolIndicator, forall_true_left]
  by_cases e : x.1.1.1 = h.1.1.2.1 (auxNode D q)
  · have hk := read_swap_family_eq_update t (fun b => some (h.1.1.2.1 b)) (h.1.2.2, h.2) q rfl
    have hIndicatorEq : indicator2 (∀ ι, (x.2 ι).1 = readCoordinate t q (h.2 ι)) =
        indicator2 ((x.2 x.1.1.1).1 = readCoordinate t q (h.2 x.1.1.1)) *
          indicator2 (∀ ι, ι ≠ x.1.1.1 → (x.2 ι).1 = readCoordinate t q (h.2 ι)) := by
      rw [← boolIndicator_and]
      refine boolIndicator_congr ⟨fun k => ⟨k _, fun ι _ => k ι⟩, fun k ι => ?_⟩
      by_cases hι : ι = x.1.1.1
      exacts [hι ▸ k.1, k.2 ι hι]
    simp only [congrFun hk, ← e, Function.update_self, hIndicatorEq]
    rw [indicator_off_update_eq t (fun ι => (x.2 ι).1) fun ι => readCoordinate t q (h.2 ι)]
    ring
  · simp [boolIndicator_of_false e]

def coordinateGrade {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, sumFamily Y (fun _ : Q D => SampleDomain Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem intervalModel_eq_agreement_sum (z₀ : B → Z₀) : fullySelectedTensor t T T₀ = weightedProductSum (wt t T T₀ fun _ =>
    univ) fun p h x =>
    growthFactor t (IsGradeExposed univ) (IsSelected univ) (fun q z => z (auxNode D q)) p h x *
      indicator2 (∀ b, p ∈ indexSet V (fun q => auxNode D q = b) → coordinateGrade t (z₀ b) p x = h.1.2.1 b) := by
  rw [fullySelectedTensor]
  congr 1
  funext p h x
  rcases p with v | q
  · simp [growthFactor]
  · by_cases e : x.1.1 = h.1.2.1 (auxNode D q) <;> simp [growthFactor, gen, coordinateGrade, e]

omit [Fintype B] [DecidableEq B] in
theorem retained_implies_grade_active_univ {a : D.A} (ha : D.IsRetained a) : IsGradeExposed univ (.inl a : Q D) :=
  ha.imp (fun h => let ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 h; ⟨i, mem_univ i, hi⟩) fun h => ⟨rfl, h⟩

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem full_grade_positions_nonempty (b : B) : (indexSet V fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b).Nonempty :=
  let ⟨a, ha, h⟩ := (hD.scheme_base_of_smooth_curve_inputs b).1
  ⟨.inr (.inl a), inr_mem_indexSet_iff.2 ⟨retained_implies_grade_active_univ h, ha⟩⟩

theorem node_halfPerimeter_loss_le (b : B) : halfSupportIntegral2 (indexPosition D '' {q | auxNode D q =
    b}) - halfSupportIntegral2 (indexPosition D '' {q | IsGradeExposed univ q ∧ auxNode D q = b}) ≤ ε := by
  have h : halfSupportIntegral2 (D.pos '' {a | D.node a = b ∧ D.IsRetained a}) ≤ halfSupportIntegral2
      (indexPosition D '' {q | IsGradeExposed univ q ∧ auxNode D q = b}) := by
    refine halfPerimeter_mono ?_ (indexPosition_image_bounded _)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨.inl a, ⟨retained_implies_grade_active_univ ha.2, ha.1⟩, rfl⟩
  linarith [(hD.scheme_base_of_smooth_curve_inputs b).2, halfPerimeter_node_subset_le (r := fun q => auxNode D q = b) hD fun _ h => h]

theorem intervalModel_le_full_with_error (z₀ : B → Z₀) (h0 : fullySelectedTensor t T T₀ ≠ 0) :
    growthTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mkLabeled (fullySelectedTensor t T T₀) (D.extendedPositions y)) ≤ F.val (mkLabeled (growthTensor t T T₀
        (fun _ => univ) univ) (D.extendedPositions y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hsub : ∀ b, (indexSet V fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b) ⊆ indexSet V fun q => auxNode D q = b :=
    fun b => indexSet_mono fun _ h => h.2
  have hFiber : ∀ b, ∀ u ∈ indexSet V fun q : Q D => IsGradeExposed univ q ∧ auxNode D q = b, ∀ (h : CombinedTensorIndex Z₀ W₀ X X₀ t) x,
      growthFactor t (IsGradeExposed univ) (IsSelected univ) (fun q z => z (auxNode D q)) u h x ≠ 0 →
          coordinateGrade t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_indexSet v)
    · obtain ⟨hq, rfl⟩ := inr_mem_indexSet_iff.1 hu
      exact of_boolIndicator_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  have v1 := val_agreement_product_sum_le F (D.extendedPositions y) (wt t T T₀ fun _ => univ) (fun b =>
      coordinateGrade t (z₀ b)) (fun b h => h.1.2.1 b)
    (full_grade_positions_nonempty hD) hsub hFiber
  have v2 := mul_le_mul_of_nonneg_right (sum_le_card_nsmul univ _ ε fun b _ => node_halfPerimeter_loss_le hD b)
    (Real.log_natCast_nonneg (Fintype.card Z₀))
  rw [← intervalModel_eq_agreement_sum t T T₀ z₀, ← growthTensor] at v1
  simp only [extendedPositions_image_indexSet] at v1
  rw [card_univ, nsmul_eq_mul] at v2
  exact ⟨ne_zero_of_agreement_sum_ne_zero (full_grade_positions_nonempty hD) hsub hFiber
      (intervalModel_eq_agreement_sum t T T₀ z₀ ▸ h0), by linarith⟩

theorem exposeGrades_add_action_le_full (h0 : T₀ ≠ 0) (hact : t.weightedLabelSum T ≠ 0) : growthTensor t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (mkLabeled (T₀.exposeGrades D.node) (Sum.elim y D.pos)) + F.val (mkLabeled (t.weightedLabelSum T) (D.extendedPositions y)) ≤
      F.val (mkLabeled (growthTensor t T T₀ (fun _ => univ) univ) (D.extendedPositions y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) + (1 - Fintype.card Z₀) * ∑ b, t.nodeEntropy b := by
  have hc := (pushed_grades_restrict_copy_all T₀).ne_zero_of_ne_zero (push_ne_zero (expose_grades_ne_zero T₀
      hD.jet_block_map_eq_top h0) _)
  have ha := (aux_tensor_restrict_full_box t T).ne_zero_of_ne_zero hact
  have he := empty_component_tensor_ne_zero (V := V) t
  have hp : bigTensor (X := fun (_ : Z₀) _ => CoordinatePair t × SegmentOutputs t) (fun _ =>
      int_matrix_ext_of_mod_mul_vec t V ∅) ≠ 0 := bigTensor_ne_zero fun _ => he
  have hres := rat_restricts_tensor_product t T T₀
  have hTensorNe : fullySelectedTensor t T T₀ ≠ 0 := fun h => hres.ne_zero_of_ne_zero (tensor_ne_zero (tensor_ne_zero hc ha) hp)
    (by rw [h]; exact funext fun _ => mul_zero _)
  obtain ⟨hN, v1⟩ := intervalModel_le_full_with_error t T T₀ hD F y (Function.ne_iff.1 h0).choose hTensorNe
  refine ⟨hN, ?_⟩
  have v2 := F.upper_companion hres (D.extendedPositions y)
  rw [F.mul _ _ _ (tensor_ne_zero hc ha) hp, F.mul _ _ _ hc ha, F.mul _ _ _ he hTensorNe, F.bigTensor _ fun _ => he,
    le_antisymm (val_empty_le_sum_nodeEntropy t hD F y) (sum_nodeEntropy_le_val_empty t F y), sum_const, card_univ, nsmul_eq_mul] at v2
  have v3 := F.upper_companion (pushed_grades_restrict_copy_all T₀) (D.extendedPositions y)
  rw [F.push', show D.extendedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl]
    at v3
  linarith [F.upper_companion (aux_tensor_restrict_full_box t T) (D.extendedPositions y)]

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
