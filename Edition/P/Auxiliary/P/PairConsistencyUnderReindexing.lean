/- Reading edition
Shows pair consistency is preserved by extending data along injective index embeddings,
and derives reductions between pair products of different sizes via coordinate remapping
and sum-of-products decompositions.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.L.LocalCircuitsWithAdvice

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairingNetwork
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι κ A G Q J J' CodeBit BlockIndex2 Kv : Type} {T s : ℕ}

lemma pairConsistency_eq_of_embedding {e : J → J'} (he : e.Injective) {y : J × ((Bool ⊕ CodeBit) ⊕ Kv) →
    F} {y' : J' × ((Bool ⊕ BlockIndex2) ⊕ Kv) → F}
    (h0 : ∀ j, y' (j, .inl (.inl true)) = 1 → ∃ i, e i = j)
    (h1 : ∀ j b, y' (e j, .inl (.inl b)) = y (j, .inl (.inl b))) (h2 : ∀ j k, y' (e j, .inr k) = y (j, .inr k))
    (h3 : ∀ i j, (∀ k, y' (e i, .inl (.inr k)) = y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y (j, .inl (.inr k))) : pairConsistencyIndicator y' = pairConsistencyIndicator y := by
  refine (pair_indicator_eq_prod_of_embedding (K := Unit) (I := fun _ => J) (fun _ => y) y' (fun _ => e) (fun j a => ?_) fun _ i _ =>
    ⟨h1 i, h2 i, fun _ _ _ => rfl, fun j _ => ⟨fun h => he h, h3 i j⟩⟩).trans (by simp)
  obtain ⟨i, rfl⟩ := h0 j a
  exact ⟨(), i, (h1 i _).symm.trans a, rfl⟩

def extendAlongEmbeddings (e : J → J') (e' : CodeBit → BlockIndex2) (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) →
    F) : J' × ((Bool ⊕ BlockIndex2) ⊕ Kv) → F :=
  Function.extend (Prod.map e (Sum.map (Sum.map id e') id)) y 0

section
variable {e : J → J'} {e' : CodeBit → BlockIndex2} {y y' : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F}
lemma extendAlongEmbeddings_apply (he : e.Injective) (hOneLeE4 : e'.Injective) (j t) :
    extendAlongEmbeddings e e' y (e j, Sum.map (Sum.map id e') id t) = y (j, t) :=
  (he.prodMap ((Function.injective_id.sumMap hOneLeE4).sumMap Function.injective_id)).extend_apply y 0 (j, t)
lemma exists_preimage_of_active {j} (h : extendAlongEmbeddings e e' y (j, .inl (.inl true)) = 1) : ∃ i, e i = j := by
  by_contra n
  rw [extendAlongEmbeddings, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => n ⟨p.1, congrArg Prod.fst hp⟩] at h
  exact zero_ne_one h
lemma extend_tags_eq_iff (he : e.Injective) (hOneLeE4 : e'.Injective) (i j) :
    (∀ k, extendAlongEmbeddings e e' y (e i, .inl (.inr k)) = extendAlongEmbeddings e e' y' (e j, .inl (.inr k))) ↔
      ∀ k, y (i, .inl (.inr k)) = y' (j, .inl (.inr k)) := by
  refine ⟨fun h k => (extendAlongEmbeddings_apply he hOneLeE4 i (.inl (.inr k))).symm.trans ((h _).trans
      (extendAlongEmbeddings_apply he hOneLeE4 j (.inl (.inr k)))),
    fun h k => ?_⟩
  by_cases q : ∃ t, e' t = k
  · obtain ⟨t, rfl⟩ := q
    exact (extendAlongEmbeddings_apply he hOneLeE4 i (.inl (.inr t))).trans ((h _).trans
        (extendAlongEmbeddings_apply he hOneLeE4 j (.inl (.inr t))).symm)
  · have z : ∀ (y : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) i, extendAlongEmbeddings e e' y (i, .inl (.inr k)) = 0 := fun y i =>
      Function.extend_apply' _ _ _ (by
        rintro ⟨⟨j, (b | t) | t⟩, h⟩ <;> simp at h
        exact q ⟨t, h.2⟩)
    rw [z, z]
end

lemma reduction_of_coordRemap {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) →
    LaurentPoly} (r : (ι ⊕ Unit → F) → κ → F)
    (hr : ∀ k, DependsOnOneCoord (r · k)) (h : ∀ x, f x = g fun h => r (Sum.elim (x h) 0)) : ExactReduction 1 0 1 f g := by
  have z : DependsOnOneCoord fun x : ι ⊕ Unit → F => x (.inr ()) := .coord3 _
  refine ⟨Unit, inferInstance, _, r, by simp, hasFamilySizeWithAdvice.compare_of_coordinate_dependence
      (atom_relation z z z fun a _ _ => a = 0),
    fun x => IsSign.abelianProd fun _ => IsSign.indicator2 _, hr, fun x => ?_⟩
  refine (h x).trans ((sum_indicator_eq_mul_right (0 : BinaryVector T → Unit → F) fun u => g fun h =>
      r (Sum.elim (x h) (u h))).symm.trans ?_)
  refine sum_congr rfl fun u _ => ?_
  rw [prod_boolIndicator]
  exact congrArg (· * _) (bool_indicator_congr (by simp [funext_iff, Unique.forall_iff]))

variable [Fintype Q] [Fintype J] [Fintype J'] [Fintype CodeBit] [Fintype BlockIndex2]

lemma blockProduct_reduction_mono_card (hIndexJ : card J ≤ card J') (hK : card CodeBit ≤ card BlockIndex2) :
    ExactReduction 1 0 1 (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q) (J := J') (CodeBit := BlockIndex2) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hIndexJ
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le hK
  refine reduction_of_coordRemap (fun x p => extendAlongEmbeddings e e' (fun o => x (.inl (p.1, o))) p.2) (fun p =>
      dependsOnOneCoord_extend _ _ _) fun x => ?_
  refine prod_congr rfl fun g _ => prod_congr rfl fun q _ =>
    (pairConsistency_eq_of_embedding (y' := extendAlongEmbeddings e e' fun o => x g (q, o)) e.injective (fun j =>
        exists_preimage_of_active) ?_ ?_ ?_).symm
  · exact fun j b => extendAlongEmbeddings_apply e.injective e'.injective j (.inl (.inl b))
  · exact fun j k => extendAlongEmbeddings_apply e.injective e'.injective j (.inr k)
  · exact extend_tags_eq_iff e.injective e'.injective

lemma pairProduct_reduction_mono_card (hIndexJ : card J ≤ card J') :
    ExactReduction 1 0 1 (globalFlaggedConsistency (T := T) (J := J) (CodeBit := CodeBit) (Kv :=
        Kv)) (globalFlaggedConsistency (J := J') (CodeBit := CodeBit) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hIndexJ
  have he := e.injective
  have hi : Function.Injective (id : CodeBit → CodeBit) := Function.injective_id
  refine reduction_of_coordRemap (fun x => extendAlongEmbeddings e id fun o => x (.inl o)) (fun p =>
      dependsOnOneCoord_extend _ _ _) fun x => ?_
  refine (pairConsistency_eq_of_embedding (e := Prod.map id e) (Function.injective_id.prodMap he) (fun j a => ?_) ?_ ?_ ?_).symm
  · obtain ⟨i, h⟩ := exists_preimage_of_active a
    exact ⟨(j.1, i), Prod.ext rfl h⟩
  · exact fun j b => extendAlongEmbeddings_apply he hi j.2 (.inl (.inl b))
  · exact fun j k => extendAlongEmbeddings_apply he hi j.2 (.inr k)
  · exact fun i j => extend_tags_eq_iff (y := x i.1) (y' := x j.1) he hi i.2 j.2

lemma reduction_of_sum_prod_decomp [Fintype A] [Fintype G] {f : (ι → F) → LaurentPoly} {g : (κ → F) →
    LaurentPoly} {L : (ι ⊕ A → F) → LaurentPoly}
    (r : (ι ⊕ A → F) → G → κ → F) (hL : hasSizeBound s L) (sg : ∀ x, IsSign (L x)) (hr : ∀ n k, DependsOnOneCoord (r · n k))
    (h : ∀ x, f x = ∑ a, L (Sum.elim x a) * ∏ n, g (r (Sum.elim x a) n)) :
    ExactReduction (card Q * s) 0 (card Q * card A) (fun x : BinaryVector T → Q × ι → F => ∏ h, ∏ q, f fun p => x h (q, p))
      fun y : BinaryVector T → (Q × G) × κ → F => ∏ h, ∏ q, g fun p => y h (q, p) := by
  let res : Q → ι ⊕ A → Q × ι ⊕ Q × A := fun q => Sum.map (q, ·) (q, ·)
  have e : ∀ (x : Q × ι → F) (u : Q × A → F) q, (fun i => Sum.elim x u (res q i)) =
      Sum.elim (fun p => x (q, p)) fun p => u (q, p) := fun x u q => funext (by rintro (i | i) <;> rfl)
  refine ⟨Q × A, inferInstance, _, fun x p => r (fun i => x (res p.1.1 i)) p.1.2 p.2, by simp,
    hasFamilySizeWithAdvice.compare_of_coordinate_dependence (prod_uniform fun q => reindex_vars hL (res q)),
        fun x => IsSign.abelianProd fun _ => IsSign.abelianProd fun _ => sg _,
    fun p => (hr _ _).reindex2 _, fun x => ?_⟩
  simp only [e, h, Fintype.prod_prod_type, ← prod_mul_distrib]
  let Ψ : BinaryVector T → Q → (A → F) → LaurentPoly := fun h q a =>
    L (Sum.elim (fun p => x h (q, p)) a) * ∏ n, g (r (Sum.elim (fun p => x h (q, p)) a) n)
  refine (prod_congr rfl fun h _ => ?_).trans (sum_prod_pi fun h (u : Q × A → F) => ∏ q, Ψ h q fun p => u (q, p)).symm
  exact (sum_prod_pi (Ψ h)).symm.trans (sum_uncurry fun u => ∏ q, Ψ h q (u q)).symm

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
