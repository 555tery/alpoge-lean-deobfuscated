/- Reading edition
Combines restriction relations for tensor powers with marginal or label cost bounds to
construct extending graded valuations with prescribed upper bounds.
-/

module

public import P.Auxiliary.C.ConstrainedGradedValuationExtension

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem product_restricts_tensorPow_add (T : StructuralData B Z W V X) (y : V → P) (n m : ℕ) :
    LocallyRestricts (gradedOuterProduct (T.scale2 n) (T.scale2 m)) (Sum.elim y y) (T.scale2 (n + m)) y :=
  (outerProduct_restricts_tensor ..).trans <| LocallyRestricts.reindex_pullback (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [StructuralData.tensor2, tensor2, StructuralData.scale2, Fin.prod_univ_add, Fin.appendEquiv_apply,
          Fin.append_left, Fin.append_right, id]

theorem restricts_tensorPow_one (T : StructuralData B Z W V X) (y : V → P) : LocallyRestricts T y (T.scale2 1) y :=
  LocallyRestricts.reindex_pullback (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [StructuralData.scale2]

theorem tensorPow_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.scale2 n ≠ 0 :=
  gradedBigTensor_ne_zero (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : TensorValuation P₀} (hGPos3 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hGPos3 hG

theorem exists_functional_of_marginal_bound {J : Type} [Fintype J] (p₀ : P₀) {T : StructuralData B Z W V X} (h0 :
    T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnFibers y φ → contractFibers y φ ((T.scale2 n).weightedContraction u θ) ≠ 0 →
      F.val (mkLabeled (contractFibers y φ ((T.scale2 n).weightedContraction u θ)) (to_combined_input p₀ y)) ≤ n * s) :
    ∃ ψ : GradedValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → LabeledGradedFamily (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.scale2 n, y⟩, n * s)
  have b : AdmissibleBounds F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, tensorPow_ne_zero h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, product_restricts_tensorPow_add T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : LocallyRestricts (T.scale2 0) y (scalarFamily B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          LocallyRestricts.reindex_pullback (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [StructuralData.scale2, scalarFamily, StructuralData.trivialGrading]
        obtain ⟨u, θ, φ, -, -, hle⟩ := exists_contraction_val_ge F p₀ (LocallyRestricts.trans H e) hR
        rw [F.preservesRelation2 (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, hNonzero, hle⟩ := exists_contraction_val_ge F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ hNonzero)
  obtain ⟨ψ, hψ, hb⟩ := exists_graded_extension_with_bounds p₀ hGPos3 hG b
  exact ⟨ψ, hψ, (val_mono2 ψ (restricts_tensorPow_one T y)).trans ((hb _ ⟨1, rfl⟩ (tensorPow_ne_zero h0 1)).trans_eq (by simp [o]))⟩

omit hGPos3 hG in
theorem contractFibers_empty (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractFibers (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [contractFibers, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit hGPos3 hG in
theorem labeled_product_restricts_pow_add {M' : Type} [Fintype M] [Fintype M'] (T : StructuralData B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (choices : B → Finset M) (targetChoices : B → Finset M') :
    LocallyRestricts (gradedOuterProduct ((T.scale2 n).attachLabels node choices)
        ((T.scale2 m).attachLabels node targetChoices)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.scale2 (n + m)).attachLabels node fun b => choices b ×ˢ targetChoices b) (Sum.elim y pos) := by
  refine ((attachLabels_le_outerProduct ..).outerProduct_right.trans (attachLabels_le_outerProduct
      ..).outerProduct_left).trans (LocallyRestricts.trans ?_ (outerProduct_le_attachLabels ..))
  refine LocallyRestricts.trans ?_ ((product_restricts_tensorPow_add T y n m).outerProduct_right.trans
    ((outerProduct_restricts_tensor ..).trans (labelCopy_prod_tensor_equiv node pos choices targetChoices).2).outerProduct_left)
  refine LocallyRestricts.reindex_pullback (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => exists_pow_eval_lower_bound (exists_pow_eval_lower_bound (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (exists_pow_eval_lower_bound (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem exists_functional_of_pow_bound [Nonempty V] {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, HasLabelCostBound F (T.scale2 n) y node pos (n * s) r) :
    ∃ ψ : GradedValuation P₀ B G, ψ.ExtendsTensorValuation F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (choices : B → Finset M), LabeledGradedFamily (P₀ ⊕ Empty) B × ℝ := fun n M _ choices =>
    (⟨_, _, _, _, (T.scale2 n).attachLabels node choices, y'⟩, n * s + ∑ b, r b * Real.log (choices b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {choices : B → Finset M}, (∀ b, (choices b).Nonempty) →
      (T.scale2 n).attachLabels node choices ≠ 0 := fun n M _ choices hM =>
    (outerProduct_le_attachLabels _ node choices y').ne_zero_of_ne_zero (gradedOuterProduct_ne_zero
        (tensorPow_ne_zero h0 n) (labelCopy_ne_zero node hM))
  have b : AdmissibleBounds F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (choices : B → Finset M),
      (∀ b, (choices b).Nonempty) ∧ w = o n M choices} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, choices, hM, rfl⟩ _ ⟨m, M', _, targetChoices, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => choices b ×ˢ targetChoices b,
        fun b => (hM b).product (hM' b), rfl⟩,
        labeled_product_restricts_pow_add T _ node _ n m choices targetChoices, le_of_eq ?_⟩
      have e : ∀ b, Real.log (choices b ×ˢ targetChoices b).card = Real.log (choices b).card + Real.log
          (targetChoices b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, choices, hM, rfl⟩ R hR H
      have H' : LocallyRestricts (StructuralData.trivialGrading B R.T) (Sum.inl ∘ R.y) ((T.scale2 n).attachLabels node choices) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, hNonzero, hle⟩ := exists_contraction_val_ge F p₀ H' hR
      rw [contractFibers_empty] at hNonzero hle
      exact hle.trans (h n M choices u θ hNonzero)
  obtain ⟨ψ, hψ, hb⟩ := exists_graded_extension_with_bounds p₀ hGPos3 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {choices : B → Finset M}, (∀ b, (choices b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (component2 node choices) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (choices b).card := fun n M _ choices hM => by
    rw [← pow, ← val_gradedOuterProduct ψ (tensorPow_ne_zero h0 n) (labelCopy_ne_zero node hM)]
    exact (val_mono2 ψ (outerProduct_le_attachLabels ..)).trans (hb _ ⟨n, M, _, choices, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.comap2 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (choices := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := nonneg2 ψ (component2 node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (choices := binaryLabelSet b) fun b' => ⟨false, by unfold binaryLabelSet; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [binaryLabelSet, hb]) (by simp)] at this
    rw [GradedValuation.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (val_mono2 ψ (binaryCopy_le_labelCopy node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [binaryLabelSet]))

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
