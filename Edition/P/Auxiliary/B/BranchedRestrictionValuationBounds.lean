/- Reading edition
Evaluates branched restrictions of graded families as sums over chosen markers, and
establishes placement bounds for valuations including bounds from component estimates,
tensor powers, and convex combinations of placements.
-/

module

public import P.Auxiliary.G.GradedFamilyFunctionalEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorPowers
variable {B Z W V A M Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A] [Fintype M] {T : StructuralData B Z W V X}

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem tensorPow_ne_zero (h0 : T ≠ 0) (n : ℕ) : T.scale2 n ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  intro h
  exact prod_ne_zero_iff.2 (fun _ _ => hx) (congrFun₃ h (fun b _ => z b) (fun b _ => w b) fun v _ => x v)

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
open Classical in
theorem branch_restrict_apply (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) (u : B → Z × M → W)
    (θ : B → Z × M → ℚ) (x : ∀ p, sumFamily X (fun _ : A => M) p) :
    (T.attachLabels node choices).weightedContraction u θ x = ∑ m ∈ Fintype.piFinset choices, if ∀ a, x (.inr a) = m (node a) then
      T.weightedContraction (fun b z => u b (z, m b)) (fun b z => θ b (z, m b)) fun v => x (.inl v) else 0 := by
  rw [StructuralData.weightedContraction, ← (Equiv.arrowProdEquivProdArrow B (fun _ => Z) fun _ =>
      M).symm.sum_comp, Fintype.sum_prod_type,
    sum_comm, ← sum_subset (subset_univ (Fintype.piFinset choices))]
  · refine sum_congr rfl fun m hm => ?_
    rw [Fintype.mem_piFinset] at hm
    by_cases hx : ∀ a, x (.inr a) = m (node a) <;> simp [StructuralData.attachLabels, StructuralData.weightedContraction, hm, hx]
  · intro m _ hm
    rw [Fintype.mem_piFinset] at hm
    simp [StructuralData.attachLabels, hm]

omit [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
theorem nonempty_of_branch_restrict_ne_zero {node : A → B} {choices : B → Finset M} {u : B → Z × M → W} {θ : B → Z × M → ℚ}
    (h : (T.attachLabels node choices).weightedContraction u θ ≠ 0) (b : B) : (choices b).Nonempty := by
  by_contra hb
  refine h (funext fun x => ?_)
  rw [branch_restrict_apply, Fintype.piFinset_eq_empty.2 ⟨b, not_nonempty_iff_eq_empty.1 hb⟩, sum_empty, Pi.zero_apply]

omit [Fintype W] in
theorem placementBound_of_val_le (F : TensorValuation Q) (y : V → Q) (node : A → B) (pos : A → Q) {s G : ℝ}
    (hG : F.g (Sum.elim y pos) ≤ G) (h : ∀ u θ, T.weightedContraction u θ ≠ 0 → F.val (mkLabeled (T.weightedContraction u θ) y) ≤ s) :
    HasLabelCostBound F T y node pos s fun _ => G := by
  classical
  intro M _ choices u θ h0
  let C : (B → M) → (∀ v, X v) → ℚ := fun m => T.weightedContraction (fun b z => u b (z, m b)) fun b z => θ b (z, m b)
  let S : Fintype.piFinset choices → (∀ p, sumFamily X (fun _ : A => M) p) → ℚ := fun m x =>
    if ∀ a, x (.inr a) = m.1 (node a) then C m fun v => x (.inl v) else 0
  have hsum : (T.attachLabels node choices).weightedContraction u θ = ∑ m, S m := funext fun x => by
    rw [branch_restrict_apply, Finset.sum_apply, ← sum_coe_sort]
  have hValLe7 : ∀ m, S m ≠ 0 → F.val (mkLabeled (S m) (Sum.elim y pos)) ≤ s := fun m hm => by
    have hC : C m ≠ 0 := fun hC => hm (funext fun x => by simp [S, hC])
    refine le_trans (F.val_le_of_factorization Sum.inl (S m) (C m)
      (fun p => match p with | .inl _ => fun _ => 1 | .inr a => fun μ => if μ = m.1 (node a) then 1 else 0)
      (fun _ a => a) (fun x => ?_) _) (h _ _ hC)
    simp [S, Fintype.prod_sum_type, Fintype.prod_boole]
  have hle := F.val_sum_le_log_card S (Sum.elim y pos) hValLe7 (hsum ▸ h0)
  rw [← hsum, Fintype.card_coe, Fintype.card_piFinset, Nat.cast_prod, Real.log_prod fun b _ =>
    Nat.cast_ne_zero.2 (nonempty_of_branch_restrict_ne_zero h0 b).card_pos.ne'] at hle
  rw [← mul_sum]
  refine hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hG ?_))
  exact sum_nonneg fun b _ => Real.log_natCast_nonneg _

open Classical in
private def branchFactor (node : A → B) (choices : B → Finset M) (u : B → Z × M → W) (θ : B → Z × M → ℚ) (z : B → Z)
    (w : B → W) : V ⊕ B → (∀ p, sumFamily X (fun _ : A => M) p) → ℚ
  | .inl _, _ => 1
  | .inr b, ξ => ∑ m ∈ choices b, if (∀ a, node a = b → ξ (.inr a) = m) ∧ u b (z b, m) = w b then θ b (z b, m) else 0

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq A] in
private theorem push_branch_restrict_eq_sum (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M)
    (u : B → Z × M → W) (θ : B → Z × M → ℚ) (ξ : V ⊕ B → ∀ p, sumFamily X (fun _ : A => M) p) :
    push (Sum.map id node) ((T.attachLabels node choices).weightedContraction u θ) ξ = ∑ l : (B → Z) × (B → W),
      (∏ p, branchFactor node choices u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v) := by
  classical
  simp only [push, branch_restrict_apply, Fintype.prod_sum_type, branchFactor, prod_const_one, one_mul, prod_univ_sum,
    sum_mul, Fintype.prod_ite_zero, Sum.map_inl, Sum.map_inr, id]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  have hiff : ∀ (z : B → Z) (w : B → W),
      (∀ b, (∀ a, node a = b → ξ (.inr b) (.inr a) = m b) ∧ u b (z b, m b) = w b) ↔
        (∀ a, ξ (.inr (node a)) (.inr a) = m (node a)) ∧ (fun b => u b (z b, m b)) = w := fun z w => by
    rw [forall_and, funext_iff]
    exact and_congr_left' ⟨fun h a => h _ a rfl, fun h b a hab => hab ▸ h a⟩
  simp only [hiff, Fintype.sum_prod_type]
  by_cases hx : ∀ a, ξ (.inr (node a)) (.inr a) = m (node a) <;> simp [hx, StructuralData.weightedContraction]

theorem placementBound_of_component_le (F : TensorValuation Q) (y : V → Q) (node : A → B) (c : B → Q) {s : ℝ}
    (h : ∀ z w, F.val (mkLabeled (T z w) y) ≤ s) : HasLabelCostBound F T y node (c ∘ node)
      (s + F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W)))) 0 := by
  intro M _ choices u θ h0
  have hSumElimEq : Sum.elim y (c ∘ node) = Sum.elim y c ∘ Sum.map id node := by
    rw [Sum.elim_comp_map, Function.comp_id]
  let S : (B → Z) × (B → W) → (V ⊕ B → ∀ p, sumFamily X (fun _ : A => M) p) → ℚ := fun l ξ =>
    (∏ p, branchFactor node choices u θ l.1 l.2 p (ξ p)) * T l.1 l.2 fun v => ξ (.inl v) (.inl v)
  have hsum : push (Sum.map id node) ((T.attachLabels node choices).weightedContraction u θ) = ∑ l, S l := funext fun ξ => by
    rw [push_branch_restrict_eq_sum, Finset.sum_apply]
  have hValLe7 : ∀ l, S l ≠ 0 → F.val (mkLabeled (S l) (Sum.elim y c)) ≤ s := fun l _ =>
    (F.val_le_of_factorization Sum.inl (S l) (T l.1 l.2) _ (fun v a => a (.inl v)) (fun _ => rfl) _).trans (h _ _)
  have hle := F.val_sum_le_log_card S (Sum.elim y c) hValLe7 (hsum ▸ push_ne_zero h0 _)
  rw [← hsum, F.push', ← hSumElimEq] at hle
  simpa using hle

theorem val_le_g_mul_sum_log_card (F : TensorValuation Q) (S : (∀ v, X v) → ℚ) (y : V → Q) :
    F.val (mkLabeled S y) ≤ F.g y * ∑ v, Real.log (Fintype.card (X v)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [F.preservesRelation2 S y fun u => hV.elim u]
  · exact F.val_le_of_ball (LabeledTensor.bound_self (mkLabeled S y)) (y v₀) (F.g_nonneg2 y) (F.d_le_g y v₀)

theorem exists_tensorPow_placementBound (F : TensorValuation Q) (T : StructuralData B Z W V X) (y : V → Q) (c : B → Q) : ∃ C, 0 ≤ C ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (n : ℕ),
      HasLabelCostBound F (T.scale2 n) y node (c ∘ node) (n * C) 0 := by
  refine ⟨F.g y * ∑ v, Real.log (Fintype.card (X v)) +
    F.g (Sum.elim y c) * Real.log (Fintype.card ((B → Z) × (B → W))), ?_, fun A _ _ node n => ?_⟩
  · exact add_nonneg (mul_nonneg (F.g_nonneg2 _) (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (mul_nonneg (F.g_nonneg2 _) (Real.log_natCast_nonneg _))
  · convert placementBound_of_component_le F y node c fun z w => val_le_g_mul_sum_log_card F (T.scale2 n z w) y using 1
    have hcard : Fintype.card ((B → Fin n → Z) × (B → Fin n → W)) = Fintype.card ((B → Z) × (B → W)) ^ n := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm]
    simp only [hcard, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
    ring

omit [Fintype W] in
theorem placementBound_convex_comb {F : Flat} {y : V → EuclideanPlane} {node : A → B} {pos pos' : A →
    EuclideanPlane} {s s' τ : ℝ} {r r' : B → ℝ}
    (h : HasLabelCostBound F.toTensorValuation T y node pos s r) (h' : HasLabelCostBound F.toTensorValuation
        T y node pos' s' r') (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : HasLabelCostBound F.toTensorValuation T y node (fun a => (1 - τ) • pos a + τ • pos' a) ((1 - τ) * s + τ * s')
      fun b => (1 - τ) * r b + τ * r' b := by
  intro M _ choices u θ hTheta
  have hc := (F.convexOn_val ((T.attachLabels node choices).weightedContraction u θ)).2 (Set.mem_univ (Sum.elim y pos))
    (Set.mem_univ (Sum.elim y pos')) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 τ)
  have hSumElimEq : (1 - τ) • Sum.elim y pos + τ • Sum.elim y pos' =
      Sum.elim y fun a => (1 - τ) • pos a + τ • pos' a := by
    funext p
    rcases p with v | a
    · simp [← add_smul]
    · simp
  have e1 := mul_le_mul_of_nonneg_left (h M choices u θ hTheta) (sub_nonneg.2 h1)
  have e2 := mul_le_mul_of_nonneg_left (h' M choices u θ hTheta) h0
  simp only [hSumElimEq, smul_eq_mul] at hc
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith

end AuxiliaryTheory.PlanarValuation.TensorPowers
