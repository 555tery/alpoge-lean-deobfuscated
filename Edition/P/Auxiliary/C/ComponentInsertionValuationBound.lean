/- Reading edition
Decomposes an auxiliary tensor into the component insertion and correction terms, then
combines restriction and entropy estimates to bound the valuation after insertion.
-/

module

public import P.Auxiliary.C.ComponentTensorEntropyBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀) (s : B → Finset Z₀)
  (H : Finset D.C) (i : D.C)

def fixedGradeFactor (ι : Z₀) :
    ∀ p, CombinedTensorIndex Z₀ W₀ X X₀ t → sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p → ℚ :=
  growthFactor t (IsGradeExposed (insert i H)) (IsSelected (insert i H)) fun q z => if auxClass D q = some i then ι else z (auxNode D q)

def imported_height_final_tail : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (fun h : CombinedTensorIndex Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => fixedGradeFactor t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def gradeCorrection (ι : Z₀) : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => SampleDomain Z₀ W₀ t) p) → ℚ :=
  weightedProductSum (wt t T T₀ (drop s (D.nodeOf i) ι)) (fixedGradeFactor t H i ι)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] in
theorem weight_drop_eq (b : B) (ι : Z₀) (h : CombinedTensorIndex Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = indicator2 (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  rw [wt, wt, ← mul_assoc (indicator2 (_ ≠ ι)), ← boolIndicator_and]
  congr 1
  refine boolIndicator_congr ((Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S).trans ?_)
  rw [mem_erase, and_assoc]
  refine and_congr_right fun _ => ⟨fun k b' => ?_, fun k => ⟨k b, fun b' _ => k b'⟩⟩
  by_cases e : b' = b
  exacts [e ▸ k.1, k.2 b' e]

omit [Fintype B] [DecidableEq B] in
theorem grade_active_insert_iff {H : Finset D.C} {i : D.C} {q : Q D} :
    IsGradeExposed (insert i H) q ↔ auxClass D q = some i ∨ IsGradeExposed H q := by
  rw [IsGradeExposed, IsGradeExposed, selected_insert_iff, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem fixedGradeFactor_off_component (ι : Z₀) {q : Q D} (hq : auxClass D q ≠ some i) (h :
    CombinedTensorIndex Z₀ W₀ X X₀ t) (x : SampleDomain Z₀ W₀ t) :
    fixedGradeFactor t H i ι (.inr q) h x = growthFactor t (IsGradeExposed H) (IsSelected H) (fun q z =>
        z (auxNode D q)) (.inr q) h x := by
  simp only [fixedGradeFactor, growthFactor, grade_active_insert_iff, selected_insert_iff, hq, false_or, ite_false]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem fixedGradeFactor_on_component (ι : Z₀) {q : Q D} (hq : auxClass D q = some i) (h :
    CombinedTensorIndex Z₀ W₀ X X₀ t) (x : SampleDomain Z₀ W₀ t) :
    fixedGradeFactor t H i ι (.inr q) h x = indicator2 (q.isLeft → x.1.2 = h.1.2.2 (auxNode D q)) * indicator2 (x.1.1 = ι) *
      (post t q (readCoordinate t q (h.2 ι)) x.2.2 * indicator2 (∀ ι', ι' ≠ ι → x.2.1 ι' = readCoordinate t q (h.2 ι'))) := by
  simp only [fixedGradeFactor, growthFactor, gen, singleCoordinateWeight, grade_active_insert_iff,
      selected_insert_iff, hq, true_or, ite_true, box_coord_of_active t trivial,
    forall_true_left]

variable {ε γ₀ : ℝ} (hD : D.Good ε γ₀)
include hD

theorem auxiliary_eq_insert_add_corrections : imported_height_final_tail t T T₀ s H i =
    growthTensor t T T₀ s (insert i H) + ∑ ι, gradeCorrection t T T₀ s H i ι := by
  funext x
  simp only [imported_height_final_tail, growthTensor, gradeCorrection, weightedProductSum, Fintype.sum_prod_type (α₂ :=
      Z₀), Pi.add_apply, Finset.sum_apply, weight_drop_eq]
  rw [sum_comm (γ := Z₀), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have right : ∀ p, growthFactor t (IsGradeExposed (insert i H)) (IsSelected (insert i H)) (fun q z => z (auxNode D q)) p h (x p) =
      fixedGradeFactor t H i (h.1.2.1 (D.nodeOf i)) p h (x p) := by
    rintro (v | q)
    · rfl
    · by_cases hq : auxClass D q = some i <;> simp only [fixedGradeFactor, growthFactor, hq, ite_true, ite_false]
      rw [aux_node_eq_class_node hD hq]
  simp only [right]
  rw [← sum_boolIndicator_eq_mul_rev (h.1.2.1 (D.nodeOf i)) fun ι => wt t T T₀ s h * ∏ p, fixedGradeFactor t H i ι p h (x p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.nodeOf i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem factor_before_insertion {q : Q D} (hq : auxClass D q = some i) (h : CombinedTensorIndex Z₀ W₀ X X₀ t) (x : SampleDomain Z₀ W₀ t) :
    growthFactor t (IsGradeExposed H) (IsSelected H) (fun q z => z (auxNode D q)) (.inr q) h x =
      indicator2 (q.isLeft → x.1.2 = h.1.2.2 (auxNode D q)) * indicator2 (x.2.1 = fun ι => readCoordinate t q (h.2 ι)) := by
  simp only [growthFactor, gen, indexed_box_of_inactive t (not_selected_of_class_not_mem hi hq),
      not_exposed_of_class_not_mem hD hi hq, IsEmpty.forall_iff,
    boolIndicator_true, mul_one]

theorem auxiliary_ratRestricts_tensor_copy [Nonempty Z₀] :
    RatRestricts (imported_height_final_tail t T T₀ s H i) (tensor2 (growthTensor t T T₀ s H) (equalityTensor Z₀
        (indexSet V fun q => auxClass D q = some i))) := by
  rw [growthTensor, equalityTensor, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.reindex4 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [fixedGradeFactor, growthFactor]
  by_cases hq : auxClass D q = some i
  · refine Loc.sum2 (fun (x : SampleDomain Z₀ W₀ t) k => post t q k x.2.2)
      (fun x k => ((x.1, Function.update x.2.1 x.1.1 k, x.2.2), x.1.1)) fun h _ x => ?_
    simp only [fixedGradeFactor_on_component t H i _ hq, factor_before_insertion t hD hi hq, Equiv.refl_apply, inr_mem_indexSet_iff, hq,
      forall_true_left, indicator_update_eq]
    by_cases e : x.1.1 = h.2
    · rw [← e, ← sum_boolIndicator_eq_mul (readCoordinate t q (h.1.2 x.1.1)) fun k => post t q k x.2.2, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    · simp [e]
  · exact Loc.reindex4 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [fixedGradeFactor_off_component t H i _ hq, hq]

theorem correction_tensor_ratRestricts (ι : Z₀) : RatRestricts (tensor2 (gradeCorrection t T T₀ s H i ι)
    (int_matrix_ext_of_mod_mul_vec t V ∅))
    (tensor2 (int_matrix_ext_of_mod_mul_vec t V {i}) (growthTensor t T T₀ (drop s (D.nodeOf i) ι) H)) := by
  rw [gradeCorrection, int_matrix_ext_of_mod_mul_vec, int_matrix_ext_of_mod_mul_vec, growthTensor,
      tensor_weightedProductSum, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (swapAssignmentsEquiv t fun _ => only (D.nodeOf i) ι) (fun h => ?_) ?_
  · rw [mul_one, one_mul, weight_drop_eq, weight_drop_eq]
    by_cases e : h.1.1.2.1 (D.nodeOf i) = ι
    · simp [swapAssignmentsEquiv, e]
    have key : ∀ b, ¬only (D.nodeOf i) ι b = some (h.1.1.2.1 b) := fun b => by
      rw [only]
      split_ifs with hb
      · exact fun k => e (hb ▸ (Option.some.inj k).symm)
      · simp
    simp only [wt, swapAssignmentsEquiv, swapNodeAssignments, Equiv.coe_fn_mk, key, ite_false]
  rintro (v | q)
  · exact Loc.reindex4 (fun x => (x.2, x.1)) fun h _ x => by simp [fixedGradeFactor, growthFactor, selectedBoxFactor,
      swapAssignmentsEquiv]
  by_cases hb : auxNode D q = D.nodeOf i
  · refine Loc.subst (fun x : SampleDomain Z₀ W₀ t × CoordinatePair t × SegmentOutputs t => indicator2 (auxClass D q =
      some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), x.1.1, Function.update x.1.2.1 ι x.2.1, x.1.2.2)) fun h hh x => ?_
    have hc : only (D.nodeOf i) ι (auxNode D q) = some ι := ite_eq_left hb
    have hz : h.1.1.2.1 (auxNode D q) ≠ ι := by
      rw [mul_one, weight_drop_eq] at hh
      exact hb ▸ of_boolIndicator_ne_zero (left_ne_zero_of_mul hh)
    by_cases hq : auxClass D q = some i
    · simp only [fixedGradeFactor_on_component t H i _ hq, factor_before_insertion t hD hi hq, selectedBoxFactor,
        Sum.elim_inr, swapAssignmentsEquiv, Equiv.coe_fn_mk,
        read_coordinate_swap_fst, read_swap_family_eq_update t _ _ q hc, hc, box_coord_of_inactive t (not_selected_empty q),
        box_coord_of_active t (selected_singleton_iff.2 hq), indicator_update_eq_update, hq, forall_true_left, Option.elim_some]
      ring
    · simp only [fixedGradeFactor_off_component t H i _ hq, growthFactor, gen, selectedBoxFactor, Sum.elim_inr,
        swapAssignmentsEquiv, Equiv.coe_fn_mk,
        read_coordinate_swap_fst, read_swap_family_eq_update t _ _ q hc, hc, box_coord_of_inactive t (not_selected_empty q),
        box_coord_of_inactive t (mt selected_singleton_iff.1 hq), hq, IsEmpty.forall_iff, boolIndicator_true, one_mul, Option.elim_some]
      rw [mul_left_comm, indexed_box_update_other t _ q hz fun ι => readCoordinate t q (h.1.2 ι), mul_assoc]
  · have hq : auxClass D q ≠ some i := mt (aux_node_eq_class_node hD) hb
    have hc : only (D.nodeOf i) ι (auxNode D q) = none := ite_eq_right hb
    refine Loc.reindex4 (fun x => (x.2, x.1)) fun h _ x => ?_
    simp only [fixedGradeFactor_off_component t H i _ hq, growthFactor, selectedBoxFactor, Sum.elim_inr,
        swapAssignmentsEquiv, Equiv.coe_fn_mk,
      read_coordinate_swap_fst, read_swap_family_of_none t _ _ q hc, hc, box_coord_of_inactive t (not_selected_empty q),
      box_coord_of_inactive t (mt selected_singleton_iff.1 hq), Option.elim_none, mul_comm]

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, growthTensor t T T₀ s H ≠ 0 → F.val (mkLabeled (growthTensor t T T₀ s H) (D.extendedPositions y)) ≤ U)
include hU

theorem val_auxiliary_le [Nonempty Z₀] (h0 : imported_height_final_tail t T T₀ s H i ≠ 0) :
    F.val (mkLabeled (imported_height_final_tail t T T₀ s H i) (D.extendedPositions y)) ≤
      U + halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) := by
  have hres := auxiliary_ratRestricts_tensor_copy t T T₀ s hD hi
  have hN : growthTensor t T T₀ s H ≠ 0 := fun h => hres.ne_zero_of_ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  refine (F.upper_companion hres _).trans ((F.val_prod_le_add ..).trans (add_le_add (hU s hN) ?_))
  rw [val_copy, extendedPositions_image_indexSet]
  exact mul_le_mul_of_nonneg_right (halfPerimeter_component_indices_le hD i) (Real.log_natCast_nonneg _)

theorem val_gradeCorrection_le (ι : Z₀) (h0 : gradeCorrection t T T₀ s H i ι ≠ 0) :
    F.val (mkLabeled (gradeCorrection t T T₀ s H i ι) (D.extendedPositions y)) ≤ U - t.componentEntropy i := by
  have hres := correction_tensor_ratRestricts t T T₀ s hD hi ι
  have hN : growthTensor t T T₀ (drop s (D.nodeOf i) ι) H ≠ 0 := fun h =>
    hres.ne_zero_of_ne_zero (tensor_ne_zero h0 (empty_component_tensor_ne_zero t)) (by rw [h]; exact funext fun _ => mul_zero _)
  have h := (F.upper_companion hres (D.extendedPositions y)).trans (F.val_prod_le_add ..)
  rw [F.mul _ _ _ h0 (empty_component_tensor_ne_zero t)] at h
  linarith [hU _ hN, sum_nodeEntropy_le_val_empty t F y, val_singleton_le_sub_componentEntropy t hD F y i]

theorem val_insert_component_le [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.halfSupportIntegral (D.extendedPositions y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.componentEntropy i) (h0 : growthTensor t T T₀ s (insert i H) ≠ 0) :
    F.val (mkLabeled (growthTensor t T T₀ s (insert i H)) (D.extendedPositions y)) ≤
      U + halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hg : F.g (D.extendedPositions y) ≤ G := (F.g_le_half_support_integral _).trans hG
  have hLogCardNonneg := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hGLogTwoNonneg : 0 ≤ G * Real.log 2 := mul_nonneg ((F.g_nonneg2 _).trans hg) hLogTwoPos.le
  have hV : 0 ≤ halfSupportIntegral2 (D.pos '' {a | D.indexOf a = some i}) * Real.log (Fintype.card Z₀) :=
    mul_nonneg (halfPerimeter_nonneg (Set.toFinite _).isBounded) hLogCardNonneg
  set R := (-1 : ℚ) • ∑ ι, gradeCorrection t T T₀ s H i ι with hR
  have hsum : growthTensor t T T₀ s (insert i H) = imported_height_final_tail t T T₀ s H i + R := by
    rw [auxiliary_eq_insert_add_corrections t T T₀ s H i hD, hR, neg_one_smul, add_neg_cancel_right]
  have hValLeOfNeZero : R ≠ 0 → F.val (mkLabeled R (D.extendedPositions y)) ≤ U := fun h => by
    have := F.val_sum_le_log_card _ (D.extendedPositions y) (val_gradeCorrection_le t T T₀ s hD hi F y hU) (right_ne_zero_of_smul h)
    rw [hR, F.smul (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hg hLogCardNonneg]
  rw [hsum] at h0 ⊢
  by_cases hI : imported_height_final_tail t T T₀ s H i = 0
  · rw [hI, zero_add] at h0 ⊢
    linarith [hValLeOfNeZero h0]
  have hPolynomial := val_auxiliary_le t T T₀ s hD hi F y hU hI
  by_cases hSizePos2 : R = 0
  · rw [hSizePos2, add_zero]
    linarith
  have hunit : F.val (mkLabeled (diagonalIndicator (A := Bool) univ) (D.extendedPositions y)) ≤ G * Real.log 2 :=
      (div_le_iff₀ hLogTwoPos).1 hg
  exact (F.add _ _ _ hI hSizePos2 h0).trans (add_le_add (max_le hPolynomial (by linarith [hValLeOfNeZero hSizePos2])) hunit)

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
