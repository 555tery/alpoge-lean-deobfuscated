/- Reading edition
Expands grade exposure as a finite sum, proves nonvanishing for surjective node maps, and
constructs rational restrictions from enlarged coordinate tensors to the desired tensors.
-/

module

public import P.Auxiliary.C.ComponentTensorEntropyBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D : PlanarGrowthData B}

def gradeCopyFactor (hz : Q D → Prop) : ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1 v)
  | .inr q, h, x => indicator2 (q.isLeft → x.2 = h.2.2 (auxNode D q)) * indicator2 (hz q → x.1 = h.2.1 (auxNode D q))

def maskedGradedTensor (T₀ : StructuralData B Z₀ W₀ V X₀) (hz : Q D → Prop) : (∀ p, sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  weightedProductSum (fun h => T₀ h.2.1 h.2.2 h.1) (gradeCopyFactor hz)

variable (T₀ : StructuralData B Z₀ W₀ V X₀)

theorem copy_left_eq_grade_sum (x : ∀ p, sumFamily X₀ (fun _ : Q D => Z₀ × W₀) p) : maskedGradedTensor T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indicator2 (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [maskedGradedTensor, weightedProductSum, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), gradeCopyFactor, ← boolIndicator_and, prod_boolIndicator, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact boolIndicator_congr ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (boolIndicator_of_false hWitness.symm))

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem node_tensor_eq_sum_indicator (x : ∀ p, sumFamily X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.exposeGrades D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, indicator2 (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [StructuralData.exposeGrades, indicator2, ite_mul, one_mul, zero_mul]

def patchState {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, sumFamily Y (fun _ => M) p') → sumFamily Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.selectedPoint D.selectedPoint) q))

theorem pushed_grades_restrict_copy_all : RatRestricts (push (Sum.map id Sum.inl) (T₀.exposeGrades D.node))
    (maskedGradedTensor (D := D) T₀ fun _ => True) := by
  refine RatRestricts.trans (T := maskedGradedTensor T₀ fun q => q.isLeft)
    (RatRestricts.sub' patchState fun z => by rw [copy_left_eq_grade_sum, push, node_tensor_eq_sum_indicator]; rfl) ?_
  refine weightedProductSum_ratRestricts (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.reindex4 id fun _ _ _ => rfl
  · exact Loc.reindex4 id fun _ _ _ => by simp [gradeCopyFactor]
  · exact Loc.sum2 (fun _ _ => 1) (fun (x : Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [gradeCopyFactor] using (sum_boolIndicator_eq_mul (h.2.1 (auxNode D (.inr j))) fun _ => 1).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem expose_grades_ne_zero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.exposeGrades D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [node_tensor_eq_sum_indicator, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (boolIndicator_of_false fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (boolIndicator_of_false fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _

variable (t : Decoration D Z W) (T : StructuralData B Z W V X)

def fullBoxFactor : ∀ p, (∀ v, X v) × LabelAssignment t → sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1 v)
  | .inr q, h, x => boxCoord t (IsSelected univ q) q (readCoordinate t q h.2) x.1 x.2

def act2 : (∀ p, sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p) → ℚ := weightedProductSum (fun h =>
    nodeWeightedContraction t T h.2.1 h.1) (fullBoxFactor t)

def embedAuxFiber : ∀ p, sumFamily X t.auxFibers p → sumFamily X (fun _ : Q D => CoordinatePair t × SegmentOutputs t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (SegmentOutputs t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem full_box_point_eq_indicator (a : D.A) (l l' : t.ExtendedLabel) (m : t.Db) (o : SegmentOutputs t) :
    boxCoord t (IsSelected univ (.inl a)) (.inl a) (l, m) (l', m) o = indicator2 (D.indexOf a = none → l' = l) := by
  cases h : D.indexOf a with
  | none => rw [box_coord_of_inactive t (by simp [IsSelected, auxClass, h])]; simp
  | some i => rw [box_coord_of_active t ⟨i, mem_univ i, h⟩]; simp [post]

theorem weighted_label_sum_eq_reindexed_tensor (x : ∀ p, sumFamily X t.auxFibers p) : t.weightedLabelSum T x =
    act2 t T fun p => embedAuxFiber t p (x p) := by
  rw [act2, weightedProductSum, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, Decoration.weightedLabelSum]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, fullBoxFactor, embedAuxFiber, full_box_point_eq_indicator,
        box_coord_of_active t (first_endpoint_active_iff.2 (mem_univ _)),
        box_coord_of_inactive t second_endpoint_not_active, prod_boolIndicator, post, readCoordinate,
            Function.update_self, prod_const_one, boolIndicator_true, nodeWeightedContraction]
      split_ifs with hx
      · rw [boolIndicator_of_true hx]
        ring
      · rw [boolIndicator_of_false hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (box_coord_of_inactive t second_endpoint_not_active ..).trans (boolIndicator_of_false fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (boolIndicator_of_false hWitness.symm))

theorem aux_tensor_restrict_full_box : RatRestricts (t.weightedLabelSum T) (act2 t T) :=
    RatRestricts.sub' (embedAuxFiber t) (weighted_label_sum_eq_reindexed_tensor t T)

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
