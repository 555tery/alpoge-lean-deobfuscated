/- Reading edition
Characterizes integer factorizations through edge diagonals using vertex factors that
depend only on incident edges, and proves dimension bounds for regrouping edges and taking
tensor products.
-/

module

public import P.Auxiliary.H.HeightBoundedIntegerRestrictions

@[expose] public section

open Finset

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def AgreeOnIncidentEdges (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (AgreeOnIncidentEdges en v y y') := by
  unfold AgreeOnIncidentEdges; infer_instance

theorem contract_edge_diagonal_eq_sum (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    localApply T (edgeDiagonal en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if AgreeOnIncidentEdges en v w y then T v (x v) w else 0 := by
  simp only [localApply, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, AgreeOnIncidentEdges en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [edgeDiagonal, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem IntRestricts.exists_local_vertex_factors (h : IntRestricts S (edgeDiagonal en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if AgreeOnIncidentEdges en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, contract_edge_diagonal_eq_sum, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem IntRestricts.of_local_vertex_factors [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', AgreeOnIncidentEdges en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    IntRestricts S (edgeDiagonal en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, contract_edge_diagonal_eq_sum]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : AgreeOnIncidentEdges en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem IntRestricts.of_local_indexed_factors [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', AgreeOnIncidentEdges en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : IntRestricts S (edgeDiagonal en A) := by
  refine IntRestricts.of_local_vertex_factors (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v hv => dite_eq_right hv.symm

theorem edge_diagonal_of_fiber_card_prod_le {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    IntRestricts (edgeDiagonal (fun e' => en (r e')) A) (edgeDiagonal en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine IntRestricts.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem edge_diagonal_of_card_le (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : IntRestricts (edgeDiagonal en A)
    (edgeDiagonal en B) :=
  edge_diagonal_of_fiber_card_prod_le id fun e => by simpa [filter_eq'] using h e

abbrev EdgeDimensionBound (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  IntRestricts S (edgeDiagonal en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem EdgeDimensionBound.topPath [Nonempty V] : EdgeDimensionBound en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [localApply]⟩

theorem EdgeDimensionBound.one2 : EdgeDimensionBound en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  IntRestricts.sub' (fun _ _ _ => 0) fun _ => by simp [edgeDiagonal]

theorem EdgeDimensionBound.mono (h : EdgeDimensionBound en S n) (hn : ∀ e, n e ≤ n' e) : EdgeDimensionBound en S n' :=
  h.trans (edge_diagonal_of_card_le (by simpa using hn))

protected theorem EdgeDimensionBound.tensor2 {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : EdgeDimensionBound en S n)
    (h' : EdgeDimensionBound en T n') : EdgeDimensionBound en (tensor2 S T) fun e => n e * n' e := by
  have h1 : IntRestricts (tensor2 (edgeDiagonal en fun e => Fin (n e)) (edgeDiagonal en fun e => Fin (n' e)))
      (edgeDiagonal en fun e => Fin (n e) × Fin (n' e)) :=
    IntRestricts.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [tensor2, edgeDiagonal, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((IntRestricts.tensor2 h h').trans h1).trans (edge_diagonal_of_card_le (by simp))

protected theorem EdgeDimensionBound.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, EdgeDimensionBound en (S i) (n i)) :
    EdgeDimensionBound en (bigTensor S) fun e => ∏ i, n i e := by
  have h1 : IntRestricts (bigTensor fun i => edgeDiagonal en fun e => Fin (n i e)) (edgeDiagonal en fun e => ∀ i, Fin (n i e)) :=
    IntRestricts.sub' (fun _ z e i => z i e) fun z => by
      simp only [bigTensor, edgeDiagonal, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((IntRestricts.bigTensor h).trans h1).trans (edge_diagonal_of_card_le (by simp))

end AuxiliaryTheory
