/- Reading edition
Constructs weighted tensors from indexed equivalence relations and proves comparison,
reindexing invariance, and logarithmic weight shifts when finite auxiliary coordinates are
added.
-/

module

public import P.Auxiliary.I.InjectivelyLabeledTensorValues
public import P.Auxiliary.S.SchemeTensorsAndDimensionLimits

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ Ω Ω' M : Type} {E : Finset ℝ}

abbrev RelationFamily (κ : Type) (E : Finset ℝ) (Ω : Type) : Type := Option (κ × E) → Setoid Ω

def relationVertex : Option (κ × E) → SchemeVertex E
  | none => .inl true
  | some q => .inr q.2

def vertexSetoid (R : RelationFamily κ E Ω) (i : κ) : SchemeVertex E → Setoid Ω
  | .inl false => ⊥
  | .inl true => R none
  | .inr e => R (some (i, e))

def stepIndex (r : ρ) (i : κ) : SchemeVertex E → κ ⊕ ρ
  | .inl true => .inr r
  | _ => .inl i

def extendRelations (R : RelationFamily κ E Ω) (S : Finset (SchemeVertex E)) (M : Type) : RelationFamily κ E (Ω × M) := fun q =>
  ⟨fun a b => R q a.1 b.1 ∧ (relationVertex q ∈ S → a.2 = b.2), fun _ => ⟨(R q).refl' _, fun _ => rfl⟩,
    fun h => ⟨(R q).symm' h.1, fun hq => (h.2 hq).symm⟩,
    fun h h' => ⟨(R q).trans' h.1 h'.1, fun hq => (h.2 hq).trans (h'.2 hq)⟩⟩

theorem extend_relations_iff {R : RelationFamily κ E Ω} {S : Finset (SchemeVertex E)} {q} {a b : Ω × M} :
    extendRelations R S M q a b ↔ R q a.1 b.1 ∧ (relationVertex q ∈ S → a.2 = b.2) := Iff.rfl

theorem vertex_setoid_extend_iff {R : RelationFamily κ E Ω} {S : Finset (SchemeVertex E)} (ho : .inl false ∈
    S) (i : κ) (p : SchemeVertex E)
    (a b : Ω × M) : vertexSetoid (extendRelations R S M) i p a b ↔ vertexSetoid R i p a.1 b.1 ∧ (p ∈ S → a.2 = b.2) := by
  rcases p with (_ | _) | _
  · exact Prod.ext_iff.trans (and_congr_right fun _ => ⟨fun h _ => h, fun h => h ho⟩)
  · rfl
  · rfl

structure ValueContext (ρ κ : Type) (E : Finset ℝ) : Type 1 where
  φ : WeightedValuationBounds (SchemeVertex E)
  v : Matrix ρ κ ℤ
  P : LabeledTensor2 (SchemeVertex E)
  weight8 : P.X → ℝ
  ne : (∃ r i, v r i ≠ 0) ∨ ∃ u, P.c u ≠ 0

namespace ValueContext
variable (C : ValueContext ρ κ E)

def indeterminateValues2 (R : RelationFamily κ E Ω) : (ρ × κ × Ω) ⊕ C.P.U → SchemeVertex E → ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  | .inl (r, i, ω), p => .inl (stepIndex r i p, {ω' | vertexSetoid R i p ω ω'})
  | .inr u, p => .inr (C.P.l u p)

theorem matrix_labels_eq_iff (R : RelationFamily κ E Ω) (r r' : ρ) (i i' : κ) (ω ω' : Ω) (p : SchemeVertex E) :
    C.indeterminateValues2 R (.inl (r, i, ω)) p = C.indeterminateValues2 R (.inl (r', i', ω')) p ↔
      stepIndex r i p = stepIndex r' i' p ∧ vertexSetoid R i p ω ω' := by
  have hClassEqIff (Y : Setoid Ω) : {a | Y ω a} = {a | Y ω' a} ↔ Y ω ω' :=
    ⟨fun h => (Set.ext_iff.1 h ω').2 (Y.refl' _),
      fun h => Set.ext fun _ => ⟨fun h' => Y.trans' (Y.symm' h) h', fun h' => Y.trans' h h'⟩⟩
  simp only [indeterminateValues2, Sum.inl.injEq, Prod.mk.injEq]
  refine and_congr_right fun h => ?_
  have hs : vertexSetoid R i' p = vertexSetoid R i p := by
    rcases p with (_ | _) | _
    · rfl
    · rfl
    · rw [show i = i' from Sum.inl.inj h]
  rw [hs, hClassEqIff]

theorem labels_injective (R : RelationFamily κ E Ω) : Function.Injective (C.indeterminateValues2 R) := by
  rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') h
  · obtain ⟨h1, h2⟩ := (C.matrix_labels_eq_iff R ..).1 (congrFun h (.inl false))
    obtain ⟨h3, -⟩ := (C.matrix_labels_eq_iff R ..).1 (congrFun h (.inl true))
    rw [show i = i' from Sum.inl.inj h1, show ω = ω' from h2, show r = r' from Sum.inr.inj h3]
  · cases congrFun h (.inl false)
  · cases congrFun h (.inl false)
  · rw [C.P.inj (funext fun p => Sum.inr.inj (congrFun h p))]

variable [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω']

def combinedTensor (R : RelationFamily κ E Ω) : LabeledTensor2 (SchemeVertex E) where
  U := (ρ × κ × Ω) ⊕ C.P.U
  X := ((κ ⊕ ρ) × Set Ω) ⊕ C.P.X
  c := Sum.elim (fun u => C.v u.1 u.2.1) C.P.c
  l := C.indeterminateValues2 R
  inj := C.labels_injective R

def wt (R : RelationFamily κ E Ω) (β : κ → ℝ) : (C.combinedTensor R).X → ℝ := Sum.elim (fun a => Sum.elim β 0 a.1) C.weight8

def relationValue (R : RelationFamily κ E Ω) (β : κ → ℝ) : ℝ := (C.combinedTensor R).val C.φ (.inl false) (C.wt R β)

theorem exists_nonzero_combined_coeff [Nonempty Ω] (R : RelationFamily κ E Ω) : ∃ u, (C.combinedTensor R).c u ≠ 0 := by
  rcases C.ne with ⟨r, i, h⟩ | ⟨u, h⟩
  · exact ⟨.inl (r, i, Classical.arbitrary Ω), Int.cast_ne_zero.2 h⟩
  · exact ⟨.inr u, h⟩

theorem relation_value_le_add_of_weights [Nonempty Ω] (R : RelationFamily κ E Ω) {β β' : κ → ℝ} {c : ℝ} (hc :
    0 ≤ c) (h : ∀ i, β i ≤ β' i + c) :
    C.relationValue R β ≤ C.relationValue R β' + c := by
  refine LabeledTensor2.val_le_add_of_weights _ _ (C.exists_nonzero_combined_coeff R) ?_
  rintro (⟨r, i, ω⟩ | u)
  · exact h i
  · exact le_add_of_nonneg_right hc

theorem relation_value_le_of_injection [Nonempty Ω'] {R' : RelationFamily κ E Ω'} {R : RelationFamily κ E Ω} (e : Ω' →
    Ω) (he : Function.Injective e)
    (h : ∀ q a b, R q (e a) (e b) → R' q a b) (β : κ → ℝ) : C.relationValue R' β ≤ C.relationValue R β := by
  refine LabeledTensor2.val_le_of_label_map (N := C.combinedTensor R) (N' := C.combinedTensor R') _ _ (Sum.map (fun u =>
      (u.1, u.2.1, e u.2.2)) id)
    ?_ ?_ ?_ (C.exists_nonzero_combined_coeff R') ?_
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | u) (⟨r', i', ω'⟩ | u') p hp
    · obtain ⟨h1, h2⟩ := (C.matrix_labels_eq_iff R ..).1 hp
      refine (C.matrix_labels_eq_iff R' ..).2 ⟨h1, ?_⟩
      rcases p with (_ | _) | _
      exacts [he h2, h _ _ _ h2, h _ _ _ h2]
    · cases hp
    · cases hp
    · exact congrArg Sum.inr (Sum.inr.inj hp)
  · rintro (⟨r, i, ω⟩ | u) hu
    · obtain ⟨⟨r', i', ω'⟩ | u', h'⟩ := hu (.inl false)
      · obtain rfl : e ω' = ω := ((C.matrix_labels_eq_iff R ..).1 h').2
        exact ⟨.inl (r, i, ω'), rfl⟩
      · cases h'
    · exact ⟨.inr u, rfl⟩
  · rintro (_ | _) <;> exact le_rfl

theorem relation_value_eq_of_equiv [Nonempty Ω'] {R' : RelationFamily κ E Ω'} {R : RelationFamily κ E Ω} (e : Ω' ≃ Ω)
    (h : ∀ q a b, R q (e a) (e b) ↔ R' q a b) (β : κ → ℝ) : C.relationValue R' β = C.relationValue R β :=
  have : Nonempty Ω := ⟨e (Classical.arbitrary Ω')⟩
  le_antisymm (C.relation_value_le_of_injection e e.injective (fun q a b => (h q a b).1) β)
    (C.relation_value_le_of_injection e.symm e.symm.injective (fun q a b h' => by simpa using (h q _ _).2 h') β)

theorem relation_value_extend [Nonempty Ω] [Fintype M] [Nonempty M] (R : RelationFamily κ E Ω) {S :
    Finset (SchemeVertex E)} (ho : .inl false ∈ S)
    (β : κ → ℝ) : C.relationValue (extendRelations R S M) β = C.relationValue R fun i => β i + C.φ.g S * Real.log (Fintype.card M) := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have h1 := LabeledTensor2.val_cat (N := C.combinedTensor R) (b := Sum.isLeft) C.φ ho m₀ (by rintro (_ | _) _ <;> rfl)
      (C.exists_nonzero_combined_coeff R)
    (C.wt R β)
  refine Eq.trans ?_ (h1.trans (le_antisymm ?_ ?_))
  · refine LabeledTensor2.val_eq_measure (N := (C.combinedTensor R).cat Sum.isLeft ho m₀) (N' :=
      C.combinedTensor (extendRelations R S M)) _ _
      (Sum.elim (fun u => ⟨(.inl (u.1, u.2.1, u.2.2.1), u.2.2.2), .inl rfl⟩) fun u => ⟨(.inr u, m₀), .inr rfl⟩)
      ?_ ?_ ?_ (C.exists_nonzero_combined_coeff _) ?_
    · rintro ⟨⟨⟨r, i, ω⟩ | u, m⟩, h⟩
      · exact ⟨.inl (r, i, ω, m), rfl⟩
      · obtain rfl : m = m₀ := h.resolve_left Bool.false_ne_true
        exact ⟨.inr u, rfl⟩
    · rintro (_ | _) <;> rfl
    · rintro (⟨r, i, ω, m⟩ | u) (⟨r', i', ω', m'⟩ | u') p
      · refine Prod.ext_iff.trans (((C.matrix_labels_eq_iff R ..).and Iff.rfl).trans
          (Iff.trans ?_ (C.matrix_labels_eq_iff (extendRelations R S M) ..).symm))
        rw [vertex_setoid_extend_iff ho, and_assoc]
        by_cases hp : p ∈ S <;> simp [LabeledTensor2.cat, hp]
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => (by cases congrArg Prod.fst h), fun h => by cases h⟩
      · exact ⟨fun h => congrArg Sum.inr (Sum.inr.inj (congrArg Prod.fst h)),
          fun h => Prod.ext (congrArg Sum.inr (Sum.inr.inj h)) rfl⟩
    · rintro (_ | _) <;> rfl
  all_goals
    refine (LabeledTensor2.val_le_add_of_weights _ _ (C.exists_nonzero_combined_coeff R) (c := 0) ?_).trans_eq (add_zero _)
    rintro (_ | _) <;> simp [combinedTensor, wt, indeterminateValues2, stepIndex]

theorem relation_value_extend_family [Nonempty Ω] (R : RelationFamily κ E Ω) {q : ℕ} (n : Fin q → ℕ) (hn : ∀ k, 0 < n k)
    (S : Fin q → Finset (SchemeVertex E)) (ho : ∀ k, .inl false ∈ S k) {R' : RelationFamily κ E (Ω × ∀ k, Fin (n k))}
    (h : ∀ p a b, R' p a b ↔ R p a.1 b.1 ∧ ∀ k, relationVertex p ∈ S k → a.2 k = b.2 k) (β : κ → ℝ) :
    C.relationValue R' β = C.relationValue R fun i => β i + ∑ k, C.φ.g (S k) * Real.log (n k) := by
  induction q generalizing Ω β with
  | zero =>
    simp only [univ_eq_empty, sum_empty, add_zero]
    exact C.relation_value_eq_of_equiv (Equiv.prodUnique _ _) (fun p a b => by simp [h]) β
  | succ q ih =>
    have h0 : Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    have hq : Nonempty (∀ k : Fin q, Fin (n k.succ)) := ⟨fun k => ⟨0, hn _⟩⟩
    let e : (Ω × Fin (n 0)) × (∀ k : Fin q, Fin (n k.succ)) ≃ Ω × ∀ k, Fin (n k) :=
      (Equiv.prodAssoc ..).trans ((Equiv.refl Ω).prodCongr (Fin.consEquiv fun k => Fin (n k)))
    rw [← C.relation_value_eq_of_equiv (R' := fun p => (R' p).comap e) e (fun _ _ _ => Iff.rfl),
      ih (extendRelations R (S 0) (Fin (n 0))) (fun k => n k.succ) (fun k => hn _) (fun k => S k.succ) (fun k => ho _)
        fun p a b => (h p _ _).trans (by simp [e, extend_relations_iff, Fin.forall_fin_succ, and_assoc]),
      C.relation_value_extend R (ho 0)]
    congr 1
    funext i
    rw [Fin.sum_univ_succ, Fintype.card_fin]
    ring

end ValueContext
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
