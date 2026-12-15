/- Reading edition
Defines product, stack and tensor power constructions on weighted configurations and shows
the value functional is additive over products and stacks, scales by n under powers, and
admits a tensor power bounding trick.
-/

module

public import P.Auxiliary.D.DegenerationRateMonotonicity
public import P.Auxiliary.W.WeightedValuationBoundsByAmplification

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor
open Flat (halfSupportIntegral)
variable (F : Flat) {a b : WeightedTensor}

theorem g_eq_half_support_integral {V : Type} [Fintype V] [DecidableEq V] (y : V → EuclideanPlane) : F.g y = halfSupportIntegral y := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => hV.elim u, zero_div, ← halfSupport_const (V := V) 0]
    exact congrArg halfSupportIntegral (Subsingleton.elim ..)
  · exact F.g_eq_half_support_integral y

theorem value_of_isEmpty (hV : IsEmpty a.V) (ha : a.T ≠ 0) : a.eval3 F = a.w0 := by
  rw [eval3, show a.wt = 0 from Subsingleton.elim .., WeightedValuationBounds.weighted_zero_eq_val _ ha, ofFlat_val,
    F.preservesRelation2 _ _ fun u => hV.elim u, zero_add]

theorem mul_tensor_ne_zero (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 hb
  exact Function.ne_iff.2 ⟨Sum.rec x x', _root_.mul_ne_zero hx hx'⟩

theorem value_mul (ha : a.T ≠ 0) (hb : b.T ≠ 0) : (a.mul b).eval3 F = a.eval3 F + b.eval3 F := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 ha
  obtain ⟨x₁, -⟩ := Function.ne_iff.1 hb
  let y : a.V ⊕ b.V → EuclideanPlane := Sum.elim a.y b.y
  have h1 := weighted_val_tensor F.toTensorValuation y (push_ne_zero ha Sum.inl) (push_ne_zero hb Sum.inr)
    (fun o α => ∑ v with Sum.inl v = o, a.wt v (α v)) fun o β => ∑ v with Sum.inr v = o, b.wt v (β v)
  rw [weighted_val_push _ _ ha, weighted_val_push _ _ hb] at h1
  let : ∀ v : a.V ⊕ b.V, Fintype ((a.mul b).X v) := (a.mul b).coordinateInstance
  have h2 : (ofFlat F.toTensorValuation y).weightedValue (X := (a.mul b).X) (a.mul b).T (a.mul b).wt =
      (ofFlat F.toTensorValuation a.y).weightedValue a.T a.wt + (ofFlat F.toTensorValuation b.y).weightedValue b.T b.wt := by
    refine Eq.trans (le_antisymm ?_ ?_) h1
    · refine (ofFlat F.toTensorValuation y).weighted_le_of_pullback (X := (a.mul b).X) (Y := fun _ => (∀ v, a.X v) × ∀ v, b.X v)
        (Sum.rec (fun v x => (Function.update x₀ v x, x₁)) fun v x => (x₀, Function.update x₁ v x))
        (fun z => congrArg₂ (· * ·) (congrArg a.T (funext fun _ => (Function.update_self ..).symm))
          (congrArg b.T (funext fun _ => (Function.update_self ..).symm))) (mul_tensor_ne_zero ha hb) ?_
      rintro (v | v) x
      · simp only [Sum.inl.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, add_zero]
        exact (congrArg (a.wt v) (Function.update_self ..)).ge
      · simp only [Sum.inr.injEq, filter_eq', mem_univ, ite_true, sum_singleton, reduceCtorEq, filter_false,
          sum_empty, zero_add]
        exact (congrArg (b.wt v) (Function.update_self ..)).ge
    · refine (ofFlat F.toTensorValuation y).weighted_le_of_pullback (X := fun _ => (∀ v, a.X v) × ∀ v, b.X v) (Y := (a.mul b).X)
        (Sum.rec (fun v x => x.1 v) fun v x => x.2 v) (fun z => by rfl)
        (tensor_ne_zero (push_ne_zero ha _) (push_ne_zero hb _)) ?_
      rintro (v | v) x <;> simp [mul, filter_eq']
  change (ofFlat F.toTensorValuation y).weightedValue (X := (a.mul b).X) (a.mul b).T (a.mul b).wt + (a.w0 + b.w0) = _
  rw [h2, eval3, eval3]
  ring

open Classical in
@[reducible] def stack {M : Type} [Fintype M] (Y : M → WeightedTensor) : WeightedTensor where
  V := Σ m, (Y m).V
  X p := (Y p.1).X p.2
  T z := ∏ m, (Y m).T fun l => z ⟨m, l⟩
  y p := (Y p.1).y p.2
  wt p := (Y p.1).wt p.2
  w0 := ∑ m, (Y m).w0

theorem upper_stack_stack {M : Type} [Fintype M] (Y : M → WeightedTensor) (z : ∀ p, (stack Y).X p) :
    (stack Y).UpperStack z = ∑ m, (Y m).UpperStack fun l => z ⟨m, l⟩ := by
  have : (stack Y).UpperStack z = ∑ p : Σ m, (Y m).V, (Y p.1).wt p.2 (z p) + ∑ m, (Y m).w0 := rfl
  rw [this, Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem stack_tensor_ne_zero {M : Type} [Fintype M] {Y : M → WeightedTensor} (h : ∀ m, (Y m).T ≠ 0) : (stack Y).T ≠ 0 := by
  choose x hx using fun m => Function.ne_iff.1 (h m)
  exact Function.ne_iff.2 ⟨fun p => x p.1 p.2, prod_ne_zero_iff.2 fun m _ => hx m⟩

theorem stack_reindex_step {M M' : Type} [Fintype M] [Fintype M'] (e : M' ≃ M) (Y : M → WeightedTensor) :
    (stack Y).ForwardStep (stack fun m => Y (e m)) :=
  ForwardStep.of_predicate_reindex (a := stack Y) (b := stack fun m => Y (e m)) (fun p => ⟨e p.1, p.2⟩) (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun z _ => (e.prod_comp fun m => (Y m).T fun l => z ⟨m, l⟩).symm) (fun _ _ _ => trivial)
    fun z _ => by
      rw [upper_stack_stack, upper_stack_stack]
      exact (e.sum_comp fun m => (Y m).UpperStack fun l => z ⟨m, l⟩).ge

theorem value_stack_of_isEmpty {M : Type} [Fintype M] [IsEmpty M] (Y : M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (stack Y).eval3 F = ∑ m, (Y m).eval3 F := by
  rw [value_of_isEmpty F (a := stack Y) ⟨fun p => isEmptyElim p.1⟩ (stack_tensor_ne_zero h)]
  simp

theorem value_stack_option {M : Type} [Fintype M] (Y : Option M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) :
    (stack Y).eval3 F = ((Y none).mul (stack fun m => Y (some m))).eval3 F := by
  refine le_antisymm (ForwardStep.value_le F ?_ (stack_tensor_ne_zero h)) (ForwardStep.value_le F ?_
      (mul_tensor_ne_zero (h _) (stack_tensor_ne_zero fun _ => h _)))
  · refine ForwardStep.of_predicate_reindex (a := stack Y) (Sum.elim (fun l => ⟨none, l⟩) fun p => ⟨some p.1, p.2⟩)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (fun _ _ => True) (Sum.rec (fun _ x => x) fun _ x => x)
      (fun z _ => by exact Fintype.prod_option _) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((upper_stack_stack Y z).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (upper_stack_mul ..).trans (congrArg _ (upper_stack_stack ..))).le
  · refine ForwardStep.of_predicate_reindex (b := stack Y)
      (fun p => match p with | ⟨none, l⟩ => .inl l | ⟨some m, l⟩ => .inr ⟨m, l⟩)
      (fun p => match p with | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl) (fun _ _ => True)
      (fun p => match p with | ⟨none, _⟩ => fun x => x | ⟨some _, _⟩ => fun x => x)
      (fun z _ => Eq.symm (Fintype.prod_option _)) (fun _ _ _ => trivial) fun z _ => ?_
    exact ((upper_stack_stack ..).trans <| (Fintype.sum_option _).trans <|
      Eq.symm <| (upper_stack_mul ..).trans (congrArg _ (upper_stack_stack ..))).ge

theorem value_stack_eq_sum {M : Type} [Fintype M] (Y : M → WeightedTensor) (h : ∀ m, (Y m).T ≠ 0) : (stack Y).eval3 F =
    ∑ m, (Y m).eval3 F := by
  revert Y
  refine Fintype.induction_empty_option
    (P := fun M _ => ∀ Y : M → WeightedTensor, (∀ m, (Y m).T ≠ 0) → (stack Y).eval3 F = ∑ m, (Y m).eval3 F)
    (fun M' M _ e ih Y h => ?_) (fun Y h => ?_) (fun M _ ih Y h => ?_) M
  · let : Fintype M' := .ofEquiv M e.symm
    rw [← e.sum_comp, ← ih (fun m => Y (e m)) fun m => h _]
    refine le_antisymm (ForwardStep.value_le F (stack_reindex_step e Y) (stack_tensor_ne_zero h)) ?_
    have := ForwardStep.value_le F (stack_reindex_step e.symm fun m => Y (e m)) (stack_tensor_ne_zero fun m => h _)
    simpa only [e.apply_symm_apply] using this
  · exact value_stack_of_isEmpty F Y h
  · rw [value_stack_option F Y h, value_mul F (h _) (stack_tensor_ne_zero fun _ => h _), ih _ fun _ => h _, Fintype.sum_option]

@[reducible] def pow (a : WeightedTensor) (n : ℕ) : WeightedTensor where
  V := a.V
  X v := Fin n → a.X v
  T := scale2 n a.T
  y := a.y
  wt v x := ∑ i, a.wt v (x i)
  w0 := n * a.w0

theorem value_pow_eq_mul (ha : a.T ≠ 0) (n : ℕ) : (pow a n).eval3 F = n * a.eval3 F := by
  rw [eval3, eval3, mul_add, ← WeightedValuationBounds.weighted_tensorPow _ ha]

theorem pow_totalWeight_eq_sum (a : WeightedTensor) (n : ℕ) (z : ∀ v, (pow a n).X v) : (pow a n).UpperStack z =
    ∑ i, a.UpperStack fun v => z v i := by
  have : (pow a n).UpperStack z = ∑ v : a.V, ∑ i, a.wt v (z v i) + n * a.w0 := rfl
  rw [this, sum_comm]
  simp [UpperStack, sum_add_distrib]

open Classical in
@[reducible] def component2 (a : WeightedTensor) (u : a.V) {M : Type} (c : a.X u → M) (n : ℕ) (k : M → ℕ) : WeightedTensor :=
  { pow a n with T := fun z => if left_independent_input_proof c (z u) = k then scale2 n a.T z else 0 }

theorem value_le_of_shifted_bounds (ha : a.T ≠ 0) (u : a.V) {M : Type} (c : a.X u → M) {s : ℝ}
    (h : ∀ n k, (component2 a u c n k).T ≠ 0 → (component2 a u c n k).eval3 F ≤ n * s) : a.eval3 F ≤ s := by
  classical
  rw [eval3, ← le_sub_iff_add_le]
  refine WeightedValuationBounds.weighted_value_le _ ha fun n τ hp => ?_
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 hp
  have hT (z : ∀ v, Fin n → a.X v) (hz : ∀ v, left_independent_input_proof (fun a => a) (z v) = τ v) :
      coordinateSubmodule (fun _ a => a) a.T n τ z = (component2 a u c n (left_independent_input_proof c (z₀ u))).T z :=
    (slice_eq_pow_of_counts_eq _ _ hz).trans
      (ite_eq_left (count_eq_of_identity_count_eq c ((hz u).trans (counts_eq_of_slice_ne_zero hz₀ u).symm))).symm
  have h0 : (component2 a u c n (left_independent_input_proof c (z₀ u))).T ≠ 0 :=
    Function.ne_iff.2 ⟨z₀, hT z₀ (counts_eq_of_slice_ne_zero hz₀) ▸ hz₀⟩
  have h1 := (ofFlat F.toTensorValuation a.y).masked_pullback_le_weighted_value (n := 1) (T :=
      (component2 a u c n (left_independent_input_proof c (z₀ u))).T)
    (wt := (pow a n).wt) (w := frequencyWeight a.wt τ) (fun _ x _ => x) (fun v x => left_independent_input_proof (fun a => a) x = τ v)
    (fun z hz => by simp [scale2, hT z hz]) (fun _ => slice_eq_zero_of_counts_ne _ _)
    (fun z hz => by simp [frequency_weight_eq_sum a.wt hz]) hp
  have h2 : (ofFlat F.toTensorValuation a.y).weightedValue (component2 a u c n (left_independent_input_proof c
      (z₀ u))).T (pow a n).wt + n * a.w0 ≤ n * s := h n _ h0
  rw [Nat.cast_one, one_mul] at h1
  linarith

end AuxiliaryTheory.PlanarValuation.StackedPowers
