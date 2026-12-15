/- Reading edition
Constructs a graded tensor on a finite grid and combines restriction and valuation
estimates to obtain a nonzero binary evaluation approaching a grid-scaled lower bound.
-/

module

public import P.Auxiliary.P.PowerEvaluationLowerBound
public import P.Auxiliary.T.TensorReplicationAndFlatValuationBounds
import P.Auxiliary.F.FlatTensorValuationAveraging

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
set_option linter.unusedSectionVars false
variable {V : Type} {Input2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)]

def gridEmbedding {m : ℕ} (q : V → Fin m) (v : V) : V → Fin (m + 1) :=
  fun u => if u = v then (q u).castSucc else (q u).succ

abbrev GridBoundary (V : Type) [DecidableEq V] (m : ℕ) : Type :=
  {s : (V → Fin (m + 1)) × V // ¬ ∃ q : V → Fin m, gridEmbedding q s.2 = s.1}

def gridLabel (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) : EuclideanPlane := ∑ u, ((s.1 u : ℕ) : ℝ) • y u + y s.2

def gridFamily (T : (∀ v, Input2 v × Wo v) → ℚ) (m R : ℕ) :
    StructuralData (V → Fin m) ((∀ v, Input2 v) × Fin R) (∀ v, Wo v) (GridBoundary V m) fun s => Input2 s.1.2 × Wo s.1.2 :=
  fun z w x => ∏ t : V → Fin (m + 1), T fun v =>
    if h : ∃ q : V → Fin m, gridEmbedding q v = t then ((z h.choose).1 v, w h.choose v) else x ⟨(t, v), h⟩

theorem grid_embedding_injective {m : ℕ} (v : V) : Function.Injective fun q : V → Fin m => gridEmbedding q v := by
  intro q q' h
  funext u
  have hu := congrFun h u
  by_cases huv : u = v <;> simpa [gridEmbedding, huv] using hu

private theorem exists_preimage_of_avoid_boundary {m : ℕ} {t : V → Fin (m + 1)} {v : V}
    (h : ∀ u, t u ≠ if u = v then Fin.last m else 0) : ∃ q : V → Fin m, gridEmbedding q v = t := by
  have hq : ∀ u, ∃ i : Fin m, (if u = v then i.castSucc else i.succ) = t u := fun u => by
    have hu := h u
    split_ifs at hu ⊢
    exacts [Fin.exists_castSucc_eq.2 hu, Fin.exists_succ_eq.2 hu]
  choose q hq using hq
  exact ⟨q, funext hq⟩

instance [Nonempty V] (m : ℕ) : Nonempty (GridBoundary V m) :=
  ⟨⟨(fun _ => Fin.last m, Classical.arbitrary V), fun ⟨q, hq⟩ => by
    simpa [gridEmbedding, (Fin.castSucc_lt_last _).ne] using congrFun hq (Classical.arbitrary V)⟩⟩

theorem grid_boundary_card_bound (m : ℕ) :
    Fintype.card (GridBoundary V m) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
  have hu : ∀ s : GridBoundary V m, ∃ u, s.1.1 u = if u = s.1.2 then Fin.last m else 0 := fun s => by
    by_contra h
    exact s.2 (exists_preimage_of_avoid_boundary (not_exists.1 h))
  choose u hu using hu
  let f : GridBoundary V m × Fin (m + 1) → (V × V) × (V → Fin (m + 1)) := fun p =>
    ((p.1.1.2, u p.1), Function.update p.1.1.1 (u p.1) p.2)
  have hf : Function.Injective f := by
    rintro ⟨s, j⟩ ⟨s', j'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨⟨hv, hValueEq⟩, ht⟩ := h
    rw [← hValueEq] at ht
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun w => ?_) hv)) (by simpa using congrFun ht (u s))
    by_cases hw : w = u s
    · rw [hw, hu s, hv, hValueEq, hu s']
    · simpa [hw] using congrFun ht w
  simpa [sq] using Fintype.card_le_of_injective f hf

theorem grid_label_norm_le (y : V → EuclideanPlane) {m : ℕ} (s : (V → Fin (m + 1)) × V) :
    ‖gridLabel y s‖ ≤ (m + 1) * ∑ u, ‖y u‖ := by
  have h1 : ‖∑ u, ((s.1 u : ℕ) : ℝ) • y u‖ ≤ m * ∑ u, ‖y u‖ := by
    rw [mul_sum]
    refine norm_sum_le_of_le _ fun u _ => ?_
    rw [norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (s.1 u).is_le) (norm_nonneg _)
  have h2 := single_le_sum (f := fun u => ‖y u‖) (fun _ _ => norm_nonneg _) (mem_univ s.2)
  exact (norm_add_le _ _).trans (by linarith)

section LocalResults
open FlatValuationAveraging
variable {m : ℕ} {A : Type} [Fintype A] [DecidableEq A] {node : A → V → Fin m}

private def gridNode (node : A → V → Fin m) (t : V → Fin (m + 1)) (p : V × FiberSelection node) : GridBoundary V m ⊕ A :=
  if h : ∃ q : V → Fin m, gridEmbedding q p.1 = t then .inr (p.2 h.choose) else .inl ⟨(t, p.1), h⟩

private theorem grid_node_embedding (q : V → Fin m) (v : V) (a : FiberSelection node) :
    gridNode node (gridEmbedding q v) (v, a) = .inr (a q) := by
  have h : ∃ q' : V → Fin m, gridEmbedding q' v = gridEmbedding q v := ⟨q, rfl⟩
  rw [gridNode, dite_eq_left h, grid_embedding_injective v h.choose_spec]

private theorem grid_node_boundary (s : GridBoundary V m) (a : FiberSelection node) : gridNode node s.1.1 (s.1.2, a) = .inl s :=
  dite_eq_right s.2

open Classical in
private theorem evaluate_of_fiber_section {B Z W P : Type} {X : P → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
    (S : StructuralData B Z W P X) {node : A → B} (a₀ : FiberSelection node) (x : ∀ p, sumFamily X (fun _ : A => Z × W) p) :
    S.exposeGrades node x = if ∀ b a, node a = b → x (.inr a) = x (.inr (a₀ b)) then
      S (fun b => (x (.inr (a₀ b))).1) (fun b => (x (.inr (a₀ b))).2) fun v => x (.inl v) else 0 := by
  rw [StructuralData.exposeGrades, ← Fintype.sum_prod_type',
    Fintype.sum_eq_single (fun b => (x (.inr (a₀ b))).1, fun b => (x (.inr (a₀ b))).2)]
  · congr 1
    exact propext ⟨fun h b a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  · intro levelWeight2 hzw
    refine ite_eq_right fun h => hzw ?_
    have hb : ∀ b, x (.inr (a₀ b)) = (levelWeight2.1 b, levelWeight2.2 b) := fun b => by simpa only [(a₀ b).2] using h (a₀ b)
    simp only [hb]

private theorem grid_family_rat_restriction (T : (∀ v, Input2 v × Wo v) → ℚ) (R : ℕ) (hn : Function.Surjective node) :
    RatRestricts (tensor2 (bigTensor (X := fun _ _ => ∀ v, Input2 v × Wo v) fun t =>
        scheme_base_of_smooth_curve_inputs (gridNode node t) T)
      (bigTensor (X := fun _ _ => Fin R) fun q => diagonalIndicator (({a | node a = q} : Finset A).map .inr)))
      ((gridFamily T m R).exposeGrades node) := by
  classical
  obtain ⟨a₀⟩ := nonempty_fiber_selection hn
  refine RatRestricts.sub' (fun p x => match p with
    | .inl s => x.1 s.1.1 s.1.2
    | .inr a => ((fun v => (x.1 (gridEmbedding (node a) v) v).1, x.2 (node a)), fun v => (x.1 (gridEmbedding (node a) v) v).2))
    fun z => ?_
  simp only [evaluate_of_fiber_section _ a₀, tensor2, bigTensor, scheme_base_of_smooth_curve_inputs,
      replicated_tensor_apply T a₀, diagonalIndicator, Fintype.prod_ite_zero, prod_const_one,
    ite_zero_mul_ite_zero, mul_one, fun q => (a₀ q).2, forall_mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.inr_apply]
  refine if_congr ⟨fun h q a ha => ?_, fun h => ⟨fun t v a => ?_, fun q a ha a' ha' => ?_⟩⟩
    (prod_congr rfl fun t _ => congrArg T (funext fun v => ?_)) rfl
  ·
    have hCoordEq : ∀ v, (z (.inr a)).1 (gridEmbedding q v) v = (z (.inr (a₀ q))).1 (gridEmbedding q v) v := fun v => by
      simpa only [grid_node_embedding, Function.update_self] using h.1 (gridEmbedding q v) v (Function.update a₀ q ⟨a, ha⟩)
    simp only [ha, hCoordEq, h.2 q a ha _ (a₀ q).2]
  · by_cases ht : ∃ q : V → Fin m, gridEmbedding q v = t
    · obtain ⟨q, rfl⟩ := ht
      have hq := h q (a q) (a q).2
      simp only [(a q).2, Prod.mk.injEq] at hq
      rw [grid_node_embedding, grid_node_embedding]
      exact Prod.ext (congrFun hq.1.1 v) (congrFun hq.2 v)
    · rw [grid_node_boundary ⟨(t, v), ht⟩, grid_node_boundary ⟨(t, v), ht⟩]
  · have h1 := congrArg (·.1.2) (h q a ha)
    have h2 := congrArg (·.1.2) (h q a' ha')
    simp only [ha, ha'] at h1 h2
    exact h1.trans h2.symm
  · by_cases ht : ∃ q : V → Fin m, gridEmbedding q v = t
    · simp only [gridNode, dite_eq_left ht, ht.choose_spec]
    · simp only [gridNode, dite_eq_right ht]

private theorem grid_family_value_lower_bound (G : Flat) {T : (∀ v, Input2 v × Wo v) → ℚ} (h0 : T ≠ 0) (R : ℕ) [Nonempty (Fin R)]
    (hn : Function.Surjective node) (y : GridBoundary V m → EuclideanPlane) (pos : A → EuclideanPlane) :
    ∑ t, G.val (mkLabeled (replicate3 T (FiberSelection node)) (Sum.elim y pos ∘ gridNode node t)) +
      (∑ q, halfSupportIntegral2 (nodePositions node pos q)) * Real.log R ≤ G.val (mkLabeled
          ((gridFamily T m R).exposeGrades node) (Sum.elim y pos)) := by
  have := nonempty_fiber_selection hn
  refine le_trans ?_ (G.upper_companion (grid_family_rat_restriction T R hn) _)
  rw [G.mul _ _ _ (bigTensor_ne_zero fun t => regrouped_tensor_ne_zero _ h0) (bigTensor_ne_zero fun q => diagonal_ne_zero _),
    G.bigTensor _ fun t => regrouped_tensor_ne_zero _ h0, G.bigTensor _ fun q => diagonal_ne_zero _, sum_mul]
  refine add_le_add (sum_le_sum fun t _ => copied_val_le_regrouped_val _ _ _ _) (le_of_eq (sum_congr rfl fun q _ => ?_))
  rw [flat_val_fiber_diagonal G hn, Fintype.card_fin]

private theorem grid_label_embedding (y : V → EuclideanPlane) (q : V → Fin m) (v : V) :
    gridLabel y (gridEmbedding q v, v) = ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [gridLabel, ← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v), add_right_comm, add_smul,
    one_smul]
  simp only [gridEmbedding, ite_true, Fin.val_castSucc, add_right_inj]
  exact sum_congr rfl fun u hu => by simp [ne_of_mem_erase hu]

private theorem sum_grid_label_difference (y : V → EuclideanPlane) (pos : A → EuclideanPlane) (p : V × FiberSelection node) :
    ∑ t, (Sum.elim (fun s : GridBoundary V m => gridLabel y s.1) pos (gridNode node t p) - gridLabel y (t, p.1)) =
      ∑ q, pos (p.2 q) - ∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u := by
  rw [← sum_sub_distrib]
  refine (Fintype.sum_of_injective _ (grid_embedding_injective p.1) _ _ (fun t ht => ?_) fun q => ?_).symm
  · rw [grid_node_boundary ⟨(t, p.1), ht⟩, Sum.elim_inl, sub_self]
  · rw [grid_node_embedding, grid_label_embedding, Sum.elim_inr]

private theorem grid_value_sum_lower_bound (G : Flat) {T : (∀ v, Input2 v × Wo v) → ℚ} (y : V →
    EuclideanPlane) {c : ℝ} (hSpreadGain : HasSpreadGain G T y c)
    (hn : Function.Surjective node) (pos : A → EuclideanPlane) :
    (m + 1) ^ Fintype.card V * G.val (mkLabeled T y) + (∑ q, halfSupportIntegral2 (nodePositions node pos q)) * c ≤ ∑ t,
      G.val (mkLabeled (replicate3 T (FiberSelection node)) (Sum.elim (fun s => gridLabel y s.1) pos ∘ gridNode node t)) := by
  have := nonempty_fiber_selection hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ, (Fintype.card (V → Fin (m + 1)) : ℝ) = N := ⟨_, rfl⟩
  have hNPos : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  let k : FiberSelection node → EuclideanPlane := fun a =>
    N⁻¹ • (∑ q, pos (a q) + -∑ q : V → Fin m, ∑ u, ((q u : ℕ) + 1 : ℝ) • y u)
  have hk : N * Flat.halfSupportIntegral k = ∑ q, halfSupportIntegral2 (nodePositions node pos q) := by
    rw [halfSupport_smul _ (inv_pos.2 hNPos).le, halfSupport_translate, half_support_fiber_selection_sum hn,
        mul_inv_cancel_left₀ hNPos.ne']
  refine le_trans ?_ (flat_val_le_average_translates G _ _ (fun t => ∑ u, ((t u : ℕ) : ℝ) • y u) (fun p => y p.1 + k p.2) fun p => ?_)
  · rw [← hk, hN, show (m + 1 : ℝ) ^ Fintype.card V = N by simp [← hN]]
    linarith [mul_le_mul_of_nonneg_left (hSpreadGain _ k) hNPos.le]
  · rw [hN, smul_add, smul_inv_smul₀ hNPos.ne', ← sub_eq_add_neg, ← sum_grid_label_difference, ← hN, Nat.cast_smul_eq_nsmul,
      ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [gridLabel, Function.comp_apply]; abel

end LocalResults

theorem exists_binary_grid_eval_lower_bound (G : Flat) [Nonempty V] {T : (∀ v, Input2 v × Wo v) →
    ℚ} (h0 : T ≠ 0) (y : V → EuclideanPlane) {c : ℝ}
    (hSpreadGain : HasSpreadGain G T y c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ ((gridFamily T m R).scale2 ν).weightedContraction u θ ≠ 0 ∧
      ν * ((m + 1) ^ Fintype.card V * G.val (mkLabeled T y) - ε) ≤
        G.val (mkLabeled (((gridFamily T m R).scale2 ν).weightedContraction u θ) fun s => gridLabel y s.1) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have hR' : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
  have hMapNeZero : gridFamily T m R ≠ 0 := by
    refine Function.ne_iff.2 ⟨fun _ => (fun v => (x v).1, ⟨0, hR⟩), Function.ne_iff.2 ⟨fun _ v => (x v).2,
      Function.ne_iff.2 ⟨fun s => x s.1.2, ?_⟩⟩⟩
    simpa [gridFamily] using hx
  refine exists_pow_eval_lower_bound G hMapNeZero _ _ (fun A _ _ node pos hn => ?_) hε
  have hLogCardPi : Real.log (Fintype.card (∀ v, Wo v)) = ∑ v, Real.log (Fintype.card (Wo v)) := by
    rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun v _ =>
      Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨(x v).2⟩).ne']
  have hSumNonneg : 0 ≤ ∑ q, halfSupportIntegral2 (nodePositions node pos q) :=
    sum_nonneg fun q _ => halfPerimeter_nonneg ((Set.toFinite _).image _).isBounded
  have hScaledBound := mul_le_mul_of_nonneg_left hc hSumNonneg
  have hProdBound := grid_family_value_lower_bound G h0 R hn (fun s => gridLabel y s.1) pos
  have hYEstimate := grid_value_sum_lower_bound G y hSpreadGain hn pos
  rw [hLogCardPi]
  linarith

end AuxiliaryTheory.PlanarValuation
