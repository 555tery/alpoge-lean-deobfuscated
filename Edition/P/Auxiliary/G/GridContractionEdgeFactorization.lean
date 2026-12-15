/- Reading edition
Develops algebraic rules for the grid contraction of cell tensors, covering scalar
pull-out, expansion of sums and factorization into per-edge weights. It concludes that
pushed contractions integrally restrict to edge-diagonal tensors.
-/

module

public import P.Auxiliary.E.EdgeDiagonalLocalFactorizations
public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem gridContraction_smul_prod (c : ImportedHeightTransferSite g → ℚ) (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) :
    gridContraction2 (fun s => c s • B s) = (∏ s, c s) • gridContraction2 B := by
  funext x
  simp [gridContraction2, prod_mul_distrib, mul_sum]

theorem gridContraction_sum_expand {ι : ImportedHeightTransferSite g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s →
    (CellSide → Q) → ℚ) (x : Compatibility g → Q) :
    gridContraction2 (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, gridContraction2 (fun s => B s (i s)) x := by
  simp only [gridContraction2, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

def edgeWeight (a : ImportedHeightTransferSite g → CellSide → Q → ℤ) (x : Compatibility g → Q) (j : GridEdge g) : ℤ :=
  ∑ t : Q, if ∀ p, boundaryEdge p = j → t = x p then ∏ s, ∏ l, if cellEdge s l = j then a s l t else 1 else 0

theorem gridContraction_prod_eq_prod_edgeWeight (a : ImportedHeightTransferSite g → CellSide → Q → ℤ) (x : Compatibility g → Q) :
    gridContraction2 (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (edgeWeight a x j : ℚ) := by
  simp only [← Int.cast_prod, edgeWeight, prod_univ_sum, Fintype.piFinset_univ, gridContraction2, Int.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff, Int.cast_ite, Int.cast_zero]
  refine if_congr ⟨fun h j p hp => hp ▸ h p, fun h p => h _ p rfl⟩ (congrArg _ ?_) rfl
  rw [prod_comm (s := (univ : Finset (GridEdge g)))]
  refine prod_congr rfl fun s _ => ?_
  rw [prod_comm (s := (univ : Finset (GridEdge g)))]
  simp

theorem edgeWeight_congr {a a' : ImportedHeightTransferSite g → CellSide → Q → ℤ} {x x' : Compatibility g → Q} {j : GridEdge g}
    (ha : ∀ s l, cellEdge s l = j → a s l = a' s l) (hx : ∀ p, boundaryEdge p = j → x p = x' p) :
    edgeWeight a x j = edgeWeight a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall₂_congr fun p hp => by rw [hx p hp]) ?_ rfl
  exact prod_congr rfl fun s _ => prod_congr rfl fun l _ => ite_congr rfl (fun h => by rw [ha s l h]) fun _ => rfl

noncomputable def sizeProductEquiv {E : Type} (sz : ImportedHeightTransferSite g → E → ℕ) :
    (∀ w : ImportedHeightTransferSite g × E ⊕ Compatibility g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) ≃
      (∀ s i, Fin (sz s i)) × (Compatibility g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem intRestricts_push_gridContraction {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E] [DecidableEq E]
    (en : E → Bool → CellSide) (R : ImportedHeightTransferSite g → (CellSide → Q) →
        ℚ) (sz : ImportedHeightTransferSite g → E → ℕ) (hAtomCount2 : ∀ s i, 0 < sz s i)
    (hR : ∀ s, IntRestricts (R s) (edgeDiagonal en fun i => Fin (sz s i))) (π : GridEdge g → Λ) (hm : Compatibility g → Λ) :
    IntRestricts (push hm (gridContraction2 R))
      (edgeDiagonal (E := ImportedHeightTransferSite g × E ⊕ Compatibility g)
        (Sum.elim (fun w b => π (cellEdge w.1 (en w.2 b))) fun e b => cond b (hm e) (π (boundaryEdge e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose a ha hR using fun s => (hR s).exists_local_vertex_factors
  have : ∀ w : ImportedHeightTransferSite g × E ⊕ Compatibility g, Nonempty (Fin (Sum.elim (fun w =>
      sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, hAtomCount2 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  refine IntRestricts.of_local_indexed_factors (F := GridEdge g ⊕ Compatibility g) (Sum.elim π hm)
    (fun f x y => f.elim (edgeWeight (fun s l t => a s l t ((sizeProductEquiv (Q := Q) sz y).1 s)) (sizeProductEquiv sz y).2)
      fun p => if (sizeProductEquiv sz y).2 p = x p then 1 else 0) ?_ fun z => ?_
  · rintro (j | p) x y y' hy
    · refine edgeWeight_congr (fun s l hl => funext fun t => ha s l t _ _ fun i b hi => ?_) fun p hp => ?_
      · exact hy (.inl (s, i)) b (by simp [hi, hl])
      · exact congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · exact if_congr (Eq.congr_left (congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl))) rfl rfl
  · rw [← (sizeProductEquiv (Q := Q) sz).symm.sum_comp, Fintype.sum_prod_type, push, funext fun s => funext (hR s),
      gridContraction_sum_expand]
    refine sum_congr rfl fun y _ => ?_
    simp only [Equiv.apply_symm_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← gridContraction_prod_eq_prod_edgeWeight]
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp
    · intro w hw
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
      exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ p) (by simp [hp]))

end TensorWordExpansion

end AuxiliaryTheory
