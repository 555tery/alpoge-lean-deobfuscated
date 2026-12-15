/- Reading edition
Constructs auxiliary node labels and a weighted contraction, then combines a label cost
bound with segment copies to bound the initial tensor valuation.
-/

module

public import P.Auxiliary.C.ComponentTensorEntropyBounds
public import P.Auxiliary.V.ValuationCostOfExtendingAgreement

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀]
  {D : PlanarGrowthData B} (t : Decoration D Z W) (T : StructuralData B Z W V X) (T₀ : StructuralData B Z₀ W₀ V X₀) (s : B → Finset Z₀)

variable (Z₀ W₀) in
abbrev InitialLabel : Type := W₀ × (Z₀ → t.ExtendedLabel) × Option Z₀

def optionalNodeGrade (D : PlanarGrowthData B) (b : B) (ι : Z₀) : Option Z₀ := if D.pt b = true then some ι else none

variable (Z₀ W₀) in
def initialLabelSet (b : B) : Finset (InitialLabel Z₀ W₀ t) := univ ×ˢ univ ×ˢ if D.pt b = true then univ else {none}

def initialContraction : (∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : D.A => InitialLabel Z₀ W₀ t) p) → ℚ :=
  ((T.tensor2 T₀).attachLabels D.node (initialLabelSet Z₀ W₀ t)).weightedContraction (fun b z => (t.u b (z.2.2.1 z.1.2) z.1.1, z.2.1))
    fun b z => t.θ b (z.2.2.1 z.1.2) z.1.1 * indicator2 (z.1.2 ∈ s b) * indicator2 (z.2.2.2 = optionalNodeGrade D b z.1.2)

variable (X X₀ Z₀ W₀) in
abbrev InitialState : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (B → Z₀ → t.ExtendedLabel)

def initialNodeLabel (h : InitialState Z₀ W₀ X X₀ t) (b : B) : InitialLabel Z₀ W₀ t := (h.1.2.2 b, h.2 b,
    optionalNodeGrade D b (h.1.2.1 b))

def initialWeight (h : InitialState Z₀ W₀ X X₀ t) : ℚ :=
  indicator2 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    nodeWeightedContraction t T (fun b => h.2 b (h.1.2.1 b)) fun v => (h.1.1 v).1)

def initialFactor : ∀ p, InitialState Z₀ W₀ X X₀ t → sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p → ℚ
  | .inl v, h, x => indicator2 (x = h.1.1 v)
  | .inr q, h, x => indicator2 (q.isLeft → x = initialNodeLabel t h (auxNode D q))

def restrictToOriginalCoordinate {Y : V → Type} {M : Type} : ∀ p : V ⊕ D.A,
    sumFamily Y (fun _ : Q D => M) (Sum.map id Sum.inl p) → sumFamily Y (fun _ : D.A => M) p
  | .inl _, x => x
  | .inr _, x => x

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem attachLabels_eq_indicator_mul {A M : Type} (node : A → B) (choices : B → Finset M) (z : B → Z × M) (w : B → W)
    (x : ∀ p, sumFamily X (fun _ : A => M) p) : T.attachLabels node choices z w x =
      indicator2 ((∀ b, (z b).2 ∈ choices b) ∧ ∀ a, x (.inr a) = (z (node a)).2) * T (fun b => (z b).1) w fun v => x (.inl v) := by
  rw [StructuralData.attachLabels, indicator2, ite_mul, one_mul, zero_mul]
  congr

theorem initial_product_sum_eq_contraction (x : ∀ p, sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p) :
    weightedProductSum (initialWeight t T T₀ s) (initialFactor t) x = initialContraction t T T₀ s fun p =>
        restrictToOriginalCoordinate p (x (Sum.map id Sum.inl p)) := by
  let e : ((B → Z₀) × (B → W₀)) × (B → Z₀ → t.ExtendedLabel) × (B → Z) → B → (Z × Z₀) × InitialLabel Z₀ W₀ t :=
    fun k b => ((k.2.2 b, k.1.1 b), k.1.2 b, k.2.1 b, optionalNodeGrade D b (k.1.1 b))
  have he : Function.Injective e := fun k k' h => by
    simp only [e, funext_iff, Prod.ext_iff] at h ⊢
    exact ⟨⟨fun b => (h b).1.2, fun b => (h b).2.1⟩, fun b => (h b).2.2.1, fun b => (h b).1.1⟩
  rw [initialContraction, StructuralData.weightedContraction, ← Fintype.sum_of_injective e he _ _ (fun z hz => ?_) fun _ => rfl]
  · rw [weightedProductSum, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := _ × _),
      Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_]
    · refine sum_congr rfl fun idx _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun l _ => ?_
      have hmem : ∀ b, (idx.2 b, l b, optionalNodeGrade D b (idx.1 b)) ∈ initialLabelSet Z₀ W₀ t b := fun b => by
        by_cases hb : D.pt b = true <;> simp [initialLabelSet, optionalNodeGrade, hb]
      simp only [initialWeight, nodeWeightedContraction, StructuralData.weightedContraction, Fintype.prod_sum_type,
          initialFactor, prod_boolIndicator, e, attachLabels_eq_indicator_mul, StructuralData.tensor2, tensor2,
        restrictToOriginalCoordinate, mul_sum, sum_mul, prod_mul_distrib, Sum.map_inl, Sum.map_inr, id]
      refine sum_congr rfl fun z _ => ?_
      have key : (∀ q : Q D, q.isLeft → x (.inr q) = initialNodeLabel t ((fun v => x (.inl v), idx), l) (auxNode D q)) ↔ _ :=
        ⟨fun k => And.intro hmem fun a => k (.inl a) rfl,
          fun k => Sum.forall.2 ⟨fun a _ => k.2 a, fun _ h => nomatch h⟩⟩
      rw [boolIndicator_congr key]
      simp only [initialNodeLabel, auxNode, Sum.elim_inl, implies_true, boolIndicator_true]
      ring
    · obtain ⟨v, hVNe⟩ := Function.ne_iff.1 hξ
      exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
        mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (boolIndicator_of_false hVNe.symm))
  · have : ∃ b, (z b).2.2.2 ≠ optionalNodeGrade D b (z b).1.2 := by
      by_contra! k
      exact hz ⟨((fun b => (z b).1.2, fun b => (z b).2.1), fun b => (z b).2.2.1, fun b => (z b).1.1),
        funext fun b => by simp only [e, ← k b]⟩
    obtain ⟨b, hb⟩ := this
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (by rw [boolIndicator_of_false hb, mul_zero])) _

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem log_initialLabelSet_card_le {b : B} (hb : ¬D.pt b = true) : Real.log (initialLabelSet Z₀ W₀ t b).card ≤
    Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ExtendedLabel) := by
  have hl : 0 ≤ Fintype.card Z₀ * Real.log (Fintype.card t.ExtendedLabel) := by
    have := Real.log_natCast_nonneg (Fintype.card t.ExtendedLabel)
    positivity
  simp only [initialLabelSet, hb, card_product, card_univ, Fintype.card_fun, Bool.false_eq_true, ite_false, card_singleton,
    mul_one, Nat.cast_mul, Nat.cast_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card W₀) with h | h
  · simpa [h] using hl
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]

def coordinateLabel {Y : V → Type} {M : Type} : ∀ p : V ⊕ Q D, sumFamily Y (fun _ : Q D => M) p → Option M
  | .inl _, _ => none
  | .inr _, x => some x

def initialAgreementFactor (p : V ⊕ Q D) (h : InitialState Z₀ W₀ X X₀ t)
    (x : sumFamily (fun v => X v × X₀ v) (fun _ : Q D => InitialLabel Z₀ W₀ t) p) : ℚ :=
  initialFactor t p h x * indicator2 (∀ b, p ∈ indexSet V (fun q => auxNode D q = b) → coordinateLabel p x =
      some (initialNodeLabel t h b))

def input_bound_double_exp (Z₀ V : Type) [Fintype Z₀] [DecidableEq Z₀] [Fintype V] : (V ⊕ Q D → D.J → Z₀ → t.Db) → ℚ :=
  combinedTensor (fun _ : D.J => Z₀ → t.Db) fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)

def splitInitialState : CombinedTensorIndex Z₀ W₀ X X₀ t ≃ InitialState Z₀ W₀ X X₀ t × (D.J → Z₀ → t.Db) where
  toFun h := ((h.1, fun b ι => (h.2 ι).1 b), fun j ι => (h.2 ι).2 j)
  invFun h := (h.1.1, fun ι => (fun b => h.1.2 b ι, fun j => h.2 j ι))
  left_inv _ := rfl
  right_inv _ := rfl

theorem initial_tensor_ratRestricts : RatRestricts (growthTensor t T T₀ s ∅) (tensor2 (weightedProductSum
    (initialWeight t T T₀ s) (initialAgreementFactor t)) (input_bound_double_exp t Z₀ V)) := by
  rw [growthTensor, input_bound_double_exp, combinedTensor, tensor_weightedProductSum]
  refine weightedProductSum_ratRestricts (splitInitialState t) (fun _ => (mul_one _).symm) ?_
  rintro (v | q)
  · exact Loc.reindex4 (fun x => (x, Classical.arbitrary _)) fun h _ x => by simp [growthFactor, initialAgreementFactor,
      initialFactor, isComparisonPoint, splitInitialState]
  refine Loc.of_equivalence_indicator (prod_equivalence eq_equivalence (agreement_equivalence
      (fun j => indexSet V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)) (.inr q)))
    (fun h => (initialNodeLabel t (splitInitialState t h).1 (auxNode D q), (splitInitialState t h).2))
    (fun (y : InitialLabel Z₀ W₀ t × (D.J → Z₀ → t.Db)) (x : SampleDomain Z₀ W₀ t) => indicator2 (q.isLeft → x.1.2 = y.1.1) *
      indicator2 (IsGradeExposed ∅ q → some x.1.1 = y.1.2.2) *
        indicator2 (x.2.1 = fun ι => readCoordinate t q (fun _ => y.1.2.1 ι, fun j => y.2 j ι))) ?_ (fun h _ y => ?_)
    fun h _ x => ?_
  · rintro ⟨μ, m⟩ ⟨μ', m'⟩ ⟨rfl, hm⟩
    rcases q with a | j | j
    · rfl
    · simp only [readCoordinate, show m j = m' j from hm j (by simp)]
    · simp only [readCoordinate, show m j = m' j from hm j (by simp)]
  · rw [boolIndicator_and, initialAgreementFactor, initialFactor, ← boolIndicator_and]
    congr 1
    refine boolIndicator_congr ⟨fun k => Option.some.inj (k.2 _ (inr_mem_indexSet_iff.2 rfl)), fun k => ⟨fun _ => k, fun b hb => ?_⟩⟩
    exact inr_mem_indexSet_iff.1 hb ▸ congrArg some k
  · simp only [growthFactor, gen, indexed_box_of_inactive t (not_selected_empty q)]
    congr 2
    · refine boolIndicator_congr (forall_congr' fun hq => ?_)
      have hPtTrue : D.pt (auxNode D q) = true := (hq.resolve_left (not_selected_empty q)).2
      simp [initialNodeLabel, optionalNodeGrade, splitInitialState, hPtTrue]
    · rcases q with a | j | j <;> rfl

variable {ε γ₀ Φ : ℝ} (hD : D.Good ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem node_positions_nonempty (b : B) : (indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b).Nonempty :=
  let ⟨a, ha⟩ := hD.jet_block_map_eq_top b
  ⟨.inr (.inl a), inr_mem_indexSet_iff.2 ⟨rfl, ha⟩⟩

theorem val_initial_tensor_le [Fintype W] (hΦ : HasLabelCostBound F.toTensorValuation (T.tensor2 T₀) y D.node D.pos Φ fun b =>
    halfSupportIntegral2 (D.nodePoints b))
    (h0 : growthTensor t T T₀ s ∅ ≠ 0) : F.val (mkLabeled (growthTensor t T T₀ s ∅) (D.extendedPositions y)) ≤
      Φ + (∑ b, halfSupportIntegral2 (D.nodePoints b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.nodeEntropy b := by
  have hsub : ∀ b, (indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b) ⊆ indexSet V fun q => auxNode D q = b :=
    fun b => indexSet_mono fun _ h => h.2
  have hAux : ∀ b, ∀ u ∈ indexSet V fun q : Q D => q.isLeft ∧ auxNode D q = b, ∀ (h : InitialState Z₀ W₀ X X₀ t) x,
      initialFactor t u h x ≠ 0 → coordinateLabel u x = some (initialNodeLabel t h b) := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inl_not_mem_indexSet v)
    · obtain ⟨hq, rfl⟩ := inr_mem_indexSet_iff.1 hu
      exact congrArg some (of_boolIndicator_ne_zero hx hq)
  have hres := initial_tensor_ratRestricts t T T₀ s
  have h1 : weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t) ≠ 0 := fun h =>
    hres.ne_zero_of_ne_zero h0 (by rw [h]; exact funext fun _ => zero_mul _)
  have h2 : initialContraction t T T₀ s ≠ 0 := fun h => ne_zero_of_agreement_sum_ne_zero (node_positions_nonempty hD) hsub hAux h1
    (funext fun x => by rw [initial_product_sum_eq_contraction, h]; rfl)
  have v1 : F.val (mkLabeled (initialContraction t T T₀ s) (Sum.elim y D.pos)) ≤ _ := hΦ _ _ _ _ h2
  have v2 := F.val_le_of_factorization (Sum.map id Sum.inl) (weightedProductSum (initialWeight t T T₀ s)
      (initialFactor t)) (initialContraction t T T₀ s) (fun _ _ => 1)
    restrictToOriginalCoordinate (fun x => by rw [initial_product_sum_eq_contraction, prod_const_one, one_mul]) (D.extendedPositions y)
  rw [show D.extendedPositions y ∘ Sum.map id Sum.inl = Sum.elim y D.pos from funext fun p => by cases p <;> rfl] at v2
  have v3 : ∑ b, halfSupportIntegral2 (D.nodePoints b) * Real.log (initialLabelSet Z₀ W₀ t b).card ≤ ∑ b,
      halfSupportIntegral2 (D.nodePoints b) *
      (Real.log (Fintype.card W₀) + Fintype.card Z₀ * Real.log (Fintype.card t.ExtendedLabel)) := sum_le_sum fun b _ => by
    by_cases hb : D.pt b = true
    · rw [hD.halfSupportIntegral_zero_of_pt b hb, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (log_initialLabelSet_card_le t hb) (halfPerimeter_nonneg (nodePoints_bounded b))
  have hBound := val_agreement_product_sum_le F (D.extendedPositions y) (initialWeight t T T₀ s) (fun _ =>
      coordinateLabel) (fun b h => some (initialNodeLabel t h b))
    (node_positions_nonempty hD) hsub hAux
  simp only [extendedPositions_image_indexSet, left_node_image_eq_nodePoints] at hBound
  have hNonpos := mul_nonpos_of_nonpos_of_nonneg
    (sum_nonpos (s := univ) fun b _ => sub_nonpos.2 (halfPerimeter_node_subset_le (r := fun q => auxNode D q = b) hD fun _ h => h))
    (Real.log_natCast_nonneg (Fintype.card (Option (InitialLabel Z₀ W₀ t))))
  have v6 : F.val (mkLabeled (input_bound_double_exp t Z₀ V) (D.extendedPositions y)) =
      Fintype.card Z₀ * ∑ j, D.segmentLength j * Real.log (Fintype.card t.Db) := by
    simp only [input_bound_double_exp, val_multiCopy, extendedPositions_image_indexSet, halfPerimeter_segment_endpoints,
        Fintype.card_fun, Nat.cast_pow, Real.log_pow, mul_sum,
      mul_left_comm]
  have hValLe : F.val (mkLabeled (growthTensor t T T₀ s ∅) (D.extendedPositions y)) ≤ _ :=
      (F.upper_companion hres _).trans (F.val_prod_le_add ..)
  change F.val (mkLabeled (weightedProductSum (initialWeight t T T₀ s) (initialAgreementFactor t)) _) ≤ _ at hBound
  simp only [← sum_mul] at v3
  simp only [sum_nodeEntropy_eq, ← sum_mul] at v6 ⊢
  linarith

end AuxiliaryTheory.PlanarValuation.PlanarGrowthTensors
