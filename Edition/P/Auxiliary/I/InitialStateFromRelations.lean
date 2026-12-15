/- Reading edition
Builds the initial assembly from relation constraints, computes copy-constraint products
and slot cardinalities, and proves that any relation-encoded function yields an initial
state with explicit quadratic size bounds.
-/

module

public import P.Auxiliary.P.PermutationConsistentCubeAssignments
public import P.Auxiliary.T.TransferAssembly

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ toExponent2 km σ₁ sigmaPrime2 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : BaseFamily l} {val2 : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev initialAssembly (h : ContainsRelationProducts 𝓜 val2) (D₀ toExponent2 z : ℕ) [Fact (2 ≤ z)] (P :
    ProductExpansionParams) (p : GadgetParams) (km σ₁ sigmaPrime2 : ℕ) {ExtraInput : Type}
    [Fintype ExtraInput] (f : (ExtraInput → LatticeExpression l) → LaurentPoly) : ExpansionContext :=
  ⟨boundedGeneratorFamily h D₀ toExponent2, ExtraInput, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, sigmaPrime2, f⟩

def boxTensor.constraintOp {A : Type} (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C → A →
    BinaryVector T × (Pl ⊕ U)) (φ : C → (A → F) → LaurentPoly)
    (t₀ : A) : boxTensor C A Pl U → Bool → (Option A → LatticeExpression l) → LaurentPoly
  | .inl c, false => fun a => indicator2 (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma boxTensor.prod_constraintOp {A : Type} [Fintype A] (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T)
    (arg : C → A → BinaryVector T × (Pl ⊕ U))
    (φ : C → (A → F) → LaurentPoly) (t₀ : A) (a : boxTensor C A Pl U × BinaryVector T' → Option A → LatticeExpression l) :
    ∏ v, ∏ b, boxTensor.constraintOp ε arg φ t₀ v.1 b (a v) = indicator2 (∀ c t g, a (.inl (c, t), g) (some t) =
        a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, boxTensor.constraintOp, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_boolIndicator]
  rw [mul_comm]
  exact congrArg (· * _) (bool_indicator_congr ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_relationInput : card (@RelationInput val2) = val2.a + 3 := by simp [add_comm]

lemma exists_copy_reduction (h : ContainsRelationProducts 𝓜 val2) (hm : 2 * 2 ^ l ≤ toExponent2) (ha :
    val2.a + 3 ≤ z) {P : ProductExpansionParams} {p : GadgetParams}
    (hV : val2.withinBounds D₀ 0 P.i₀) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (arg : C →
        @RelationInput val2 → BinaryVector T × (Pl ⊕ U))
    (rel : C → @LocalRelation val2) {f : (BinaryVector T → Pl → F) → LaurentPoly}
    (hf : ∀ x, f x = ∑ u : BinaryVector T → U → F, ∏ g, ∏ c, @LocalRelation.ev val2 (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (boxTensor C (@RelationInput val2) Pl U)} {ρ : Equiv.Perm (@RelationInput val2)} (s1 : ∀ p,
        boxTensor.variableLabel arg (σ p) = boxTensor.variableLabel arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, boxTensor.variableLabel arg q =
        boxTensor.variableLabel arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (TaggedIndex : (Empty → F) → Prop)
    {f' : (Pl × BinaryVector T' → LatticeExpression l) → LaurentPoly} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    HasLocalProductExpansion (initialAssembly h D₀ toExponent2 z P p km σ₁ sigmaPrime2 f') 0 (card (boxTensor C
        (@RelationInput val2) Pl U × BinaryVector T') * (val2.a + 6)) TaggedIndex (fun _ => f')
      fun _ (a : boxTensor C (@RelationInput val2) Pl U × BinaryVector T' → Option (@RelationInput val2) → LatticeExpression l) =>
        indicator2 ((∀ p g, a (p, g) none = a (σ p, g + (boxTensor.agreeOff ε arg p - boxTensor.agreeOff ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (boxTensor.liftArgumentPerm ρ p, g) (some r)) := by
  have hZOut := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => boxTensor.intStep v i, fun v b _ => boxTensor.constraintOp ε arg (fun c =>
      @LocalRelation.ev val2 (rel c))
    (.inl 0) v.1 b, by simp [ValueContext.budget]; omega, by simp [ValueContext.budget]; omega,
    fun _ _ => (CoordPolynomial.const _).mono (by simp [ValueContext.budget]) zero_le, fun _ _ =>
        (CoordPolynomial.const _).mono (by simp [ValueContext.budget]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => boxTensor.exists_unique_input_slot o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact IsBoundedGenerator.eq h ..
    · simp only [boxTensor.constraintOp]
      split_ifs
      exacts [IsBoundedGenerator.branchSelector h hV hm (rel c.1) some _, IsBoundedGenerator.one2]
    all_goals exact IsBoundedGenerator.one2
  · refine (sum_le_card_nsmul _ _ (card (Option (@RelationInput val2)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_relationInput, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← boxTensor.prod_shifted_factors_eq ε arg x (fun c => @LocalRelation.ev val2 (rel c)) (.inl 0)]
    refine (boxTensor.sum_identify_eq ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @LocalRelation.ev val2 (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_boolIndicator, boxTensor.prod_constraintOp, ← mul_assoc, mul_right_comm, indicator_mul, indicator_mul]
    exact congrArg (· * _) (bool_indicator_congr ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma card_slot_le {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (boxTensor C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem initial_state (h : ContainsRelationProducts 𝓜 val2) (hm : 2 * 2 ^ l ≤ toExponent2) (ha : val2.a + 3 ≤
    z) {P : ProductExpansionParams} {p : GadgetParams}
    (hV : val2.withinBounds D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε :
        BinaryVector T' × BinaryVector l ≃+ BinaryVector T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (BinaryVector T → Pl → F) → LaurentPoly} (hf : @hasTranslationInvariantSize val2 _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((val2.a + 3) ^ 2 * y * 2 ^ T'))) :
    HasPermutationExpansion (initialAssembly h D₀ toExponent2 z P p km σ₁ sigmaPrime2 fun x : Pl × BinaryVector T' →
        LatticeExpression l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (val2.a + 3) (2 * (val2.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := exists_fiberwise_cyclic_perm (boxTensor.variableLabel arg)
  obtain ⟨ρ, r2⟩ := exists_perm_invariant_implies_const (@RelationInput val2)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = val2.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @RelationInput val2 := (Fintype.equivFinOfCardEq (card_relationInput.trans hα.symm)).symm
  have hY : card (boxTensor C (@RelationInput val2) Pl U) ≤ 2 * α * y := by
    simpa only [card_relationInput, hα] using card_slot_le (A := @RelationInput val2)
        (card_relationInput ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := exists_copy_reduction (km := km) (σ₁ := σ₁) (sigmaPrime2 := sigmaPrime2) (p :=
      p) h hm ha hV ε arg rel h3 s1 s2 r2 (Good σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') = realBound at hX hS
  have hB' : card D * (realBound * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have hFourMulLeB : 4 * (realBound * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (boxTensor C (@RelationInput val2) Pl U × BinaryVector T') := fun b =>
      Equiv.prodShear (cond b (boxTensor.liftArgumentPerm ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (boxTensor.agreeOff ε arg p - boxTensor.agreeOff ε arg (σ p)))
  let cell : Bool → Fin z → Option (@RelationInput val2) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (realBound * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    mem_fiberTranslationCentralizer_iff.2 ⟨_, fun p => cond (β k) 0 (boxTensor.agreeOff ε arg p -
        boxTensor.agreeOff ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@RelationInput val2), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, boundedProductExpansion.refl2 _, (hS.mono le_rfl ?_).congr fun ω a => bool_indicator_congr ?_,
          fun _ _ => IsCheapDecodable.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (realBound * val2.a)]
  · nlinarith [Nat.zero_le (realBound * val2.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (realBound * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
