/- Reading edition
Derives the valuation formula for attaching finite label sets by comparing copy families,
establishing logarithmic dependence on cardinality, and relating binary copies to node
costs.
-/

module

public import P.Auxiliary.T.TensorValuationsFromTrivialGrading

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : GradedValuation P B G)

theorem ite_eq_of_iff {α : Type} {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a b : α} :
    @ite α p hp a b = @ite α q hq a b := by
  by_cases hq' : q <;> simp [h, hq']

theorem ite_one_zero_and_eq_mul {p q r : Prop} {hp : Decidable p} {hq : Decidable q} {hr : Decidable r} (h : r ↔ p ∧ q) :
    @ite ℚ r hr 1 0 = @ite ℚ p hp 1 0 * @ite ℚ q hq 1 0 := by
  by_cases hp' : p <;> by_cases hq' : q <;> simp [h, hp', hq']

theorem ite_eq_mul_indicator_of_iff {p q : Prop} {hp : Decidable p} {hq : Decidable q} (h : p ↔ q) {a : ℚ} :
    @ite ℚ p hp a 0 = a * @ite ℚ q hq 1 0 := by
  by_cases hq' : q <;> simp [h, hq']

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
theorem LocallyRestricts.weighted_reindex_pullback [Fintype V'] {S : StructuralData B Z' W' V' X'} {T :
    StructuralData B Z W V X} {y' : V' → P} {y : V → P}
    (e : Z' ≃ Z) (κ : W' → W) (a : ∀ v, X' v → ℚ) {g : (∀ v, X' v) → ∀ v, X v} (hg : IsLocalMap y' y g)
    (h : ∀ z w x, S z w x = (∏ v, a v (x v)) * T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : LocallyRestricts S y' T y := by
  classical
  refine LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ =>
      1) ((Loc.abelianProd univ (L := fun v x _ => a v (x v))
    fun v _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p :=
        y' v) fun x x' _ _ h _ => by rw [h v rfl]).mul (Loc.subst hg)) fun z w x => ?_
  rw [h, applyKernel_weighted_subst]; simp

omit [Fintype Z'] [Fintype W] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] in
open Classical in
theorem LocallyRestricts.of_injOn_grades [Nonempty Z'] {S : StructuralData B Z' W' V' X'} {T :
    StructuralData B Z W V X} {y' : V' → P} {y : V → P}
    (j : B → Z' → Z) (D : B → Set Z') (hj : ∀ b, (D b).InjOn (j b)) (κ : W' → W) {K} (hK : Loc y' y K)
    (h : ∀ z w x, S z w x = if ∀ b, z b ∈ D b then applyKernel K (T (fun b => j b (z b)) fun b => κ (w b)) x else 0) :
    LocallyRestricts S y' T y := by
  refine Or.inr ⟨fun b => Function.invFunOn (j b) (D b), fun _ _ => κ,
    fun b z _ => if z ∈ j b '' D b then 1 else 0, K, hK, ?_⟩
  rw [← weightedGradeMap_applyGradedKernel]
  funext z w x
  simp only [h, weightedGradeMap, applyGradedKernel, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  rw [sum_eq_single (fun b => j b (z b)) (fun z' _ hz => ?_) (by simp)]
  · by_cases hD : ∀ b, z b ∈ D b
    · rw [ite_eq_left hD, ite_eq_left fun b => (hj b).leftInvOn_invFunOn (hD b),
        ite_eq_left fun b => Set.mem_image_of_mem _ (hD b), one_mul]
    · rw [ite_eq_right hD]
      split_ifs with h1 h2
      · exact absurd (fun b => h1 b ▸ Function.invFunOn_mem (h2 b)) hD
      · simp
      · rfl
  · split_ifs with h1 h2
    · exact absurd (funext fun b => by rw [← h1 b, Function.invFunOn_eq (h2 b)]) hz
    · simp
    · rfl

def component2 (node : A → B) (choices : B → Finset M) : StructuralData B M Unit A fun _ => M := fun z _ x => open Classical in
  if (∀ b, z b ∈ choices b) ∧ ∀ a, x a = z (node a) then 1 else 0

theorem labelCopy_ne_zero (node : A → B) {choices : B → Finset M} (h : ∀ b, (choices b).Nonempty) : component2 node choices ≠ 0 := by
  choose z hz using h
  exact graded_ne_zero_iff.2 ⟨z, default, fun a => z (node a), by simp [component2, hz]⟩

theorem attachLabels_le_outerProduct (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) (y : V ⊕ A → P) :
    LocallyRestricts (T.attachLabels node choices) y (gradedOuterProduct T (component2 node choices)) y :=
  LocallyRestricts.reindex_pullback (.refl _) (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl) fun _ _ _ =>
      ite_eq_mul_indicator_of_iff Iff.rfl

theorem outerProduct_le_attachLabels (T : StructuralData B Z W V X) (node : A → B) (choices : B → Finset M) (y : V ⊕ A → P) :
    LocallyRestricts (gradedOuterProduct T (component2 node choices)) y (T.attachLabels node choices) y :=
  LocallyRestricts.reindex_pullback (.refl _) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ =>
      (ite_eq_mul_indicator_of_iff Iff.rfl).symm

theorem labelCopy_le_of_card_le {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {choices : B → Finset M} {targetChoices : B → Finset M'} (h : ∀ b, (choices b).card ≤ (targetChoices b).card) :
    LocallyRestricts (component2 node choices) pos (component2 node targetChoices) pos := by
  classical
  choose j hm hj using fun b => (choices b).finite_toSet.exists_injOn_of_encard_le (t := (targetChoices b : Set M'))
    (by simpa using h b)
  refine LocallyRestricts.of_injOn_grades j (fun b => choices b) hj id ((Loc.abelianProd univ
    (L := fun a (x : A → M) (_ : A → M') => if x a ∈ choices (node a) then (1 : ℚ) else 0) fun a _ =>
    DependsOnlyOnLabel.compare_of_coordinate_dependence (p := pos a) fun x x' _ _ h _ => by simp only [h a rfl]).mul
    (Loc.subst (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl) fun a => j (node a)))) fun z w x => ?_
  rw [applyKernel_weighted_subst]
  simp only [component2, prod_ite_zero, prod_const_one, mem_univ, forall_const, mem_coe, id]
  by_cases hz : ∀ b, z b ∈ choices b
  · have hz' : ∀ b, j b (z b) ∈ targetChoices b := fun b => hm b (hz b)
    simp only [hz, hz', implies_true, true_and, ite_true, ite_zero_mul_ite_zero, mul_one]
    refine ite_eq_of_iff ⟨fun H => ⟨fun a => H a ▸ hz _, fun a => by rw [H a]⟩, fun H a => ?_⟩
    exact hj _ (H.1 a) (hz _) (H.2 a)
  · simp [hz]

theorem labelCopy_prod_tensor_equiv {M' : Type} [Fintype M'] (node : A → B) (pos : A → P) (choices : B → Finset M)
    (targetChoices : B → Finset M') :
    LocallyRestricts (component2 node fun b => choices b ×ˢ targetChoices b) pos ((component2 node choices).tensor2
        (component2 node targetChoices)) pos ∧
      LocallyRestricts ((component2 node choices).tensor2 (component2 node targetChoices)) pos (component2 node fun b =>
          choices b ×ˢ targetChoices b) pos := by
  have key : ∀ z w w' x, (component2 node fun b => choices b ×ˢ targetChoices b) z w x =
      (component2 node choices).tensor2 (component2 node targetChoices) z w' x := by
    intro z w w' x
    refine ite_one_zero_and_eq_mul ?_
    simp only [mem_product, Prod.ext_iff, forall_and]
    tauto
  exact ⟨LocallyRestricts.reindex_pullback (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => key ..,
    LocallyRestricts.reindex_pullback (.refl _) default (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => (key ..).symm⟩

def binaryLabelSet (b b' : B) : Finset Bool := if b' = b then univ else {false}

theorem mem_binaryLabelSet_iff {b : B} {z : B → Bool} : (∀ b', z b' ∈ binaryLabelSet b b') ↔ ∀ b', b' ≠ b → z b' = false :=
  forall_congr' fun b' => by by_cases h : b' = b <;> simp [binaryLabelSet, h]

theorem binaryCopy_le_labelCopy (node : A → B) (pos : A → P) (b : B) :
    LocallyRestricts (StructuralData.binaryCopy b {a // node a = b}) (fun a => pos a) (component2 node (binaryLabelSet b)) pos := by
  refine LocallyRestricts.reindex_pullback (.refl _) id (g := fun x a => if h : node a = b then x ⟨a, h⟩ else false)
    (fun a x x' H => ?_) fun z _ x => ?_
  · by_cases h : node a = b
    · simp only [h, dite_true]; exact H ⟨a, h⟩ rfl
    · simp only [h, dite_false]
  · simp only [StructuralData.binaryCopy, component2, mem_binaryLabelSet_iff, Equiv.refl_apply]
    refine ite_eq_of_iff (and_congr_right fun hz => ⟨fun H a => ?_, fun H a => ?_⟩)
    · by_cases h : node a = b
      · simp only [h, dite_true]; exact H ⟨a, h⟩
      · simp only [h, dite_false]; exact (hz _ h).symm
    · simpa only [a.2, dite_true] using H a

theorem labelCopy_le_binaryCopy (node : A → B) (pos : A → P) (b : B) :
    LocallyRestricts (component2 node (binaryLabelSet b)) pos (StructuralData.binaryCopy b {a // node a = b}) fun a => pos a := by
  classical
  refine LocallyRestricts.weighted_reindex_pullback (.refl _) id (fun a x => if node a ≠ b → x = false then 1 else 0)
    (IsLocalMap.of_coordinate_maps (h := Subtype.val) (fun _ => rfl) fun _ => id) fun z _ x => ?_
  simp only [StructuralData.binaryCopy, component2, mem_binaryLabelSet_iff, Equiv.refl_apply, prod_ite_zero, prod_const_one, mem_univ,
    forall_const, id]
  refine ite_one_zero_and_eq_mul ?_
  refine ⟨fun ⟨hz, H⟩ => ⟨fun a h => (H a).trans (hz _ h), hz, fun a => (H a).trans (by rw [a.2])⟩,
    fun ⟨H, hz, H'⟩ => ⟨hz, fun a => ?_⟩⟩
  by_cases h : node a = b
  · rw [h]; exact H' ⟨a, h⟩
  · rw [H a h, hz _ h]

theorem le_of_nat_mul_le_add_const {a b C : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + C) : a ≤ b := by
  by_contra hab
  have hp : 0 < a - b := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (a - b))
  rw [div_lt_iff₀ hp] at hn
  linarith [h n]

theorem monotone_mul_add_eq_log (μ : ℕ → ℝ) (mul : ∀ a b, 0 < a → 0 < b → μ (a * b) = μ a + μ b)
    (mono : ∀ a b, 0 < a → a ≤ b → μ a ≤ μ b) {k : ℕ} (hk : 0 < k) : μ k = μ 2 / Real.log 2 * Real.log k := by
  have one : μ 1 = 0 := by have := mul 1 1 one_pos one_pos; rw [mul_one] at this; linarith
  have hMuPow : ∀ a n : ℕ, 0 < a → μ (a ^ n) = n * μ a := fun a n ha => by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (by positivity) ha, ih]; push_cast; ring
  have hLog2Pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 ≤ μ 2 / Real.log 2 := div_nonneg (one ▸ mono 1 2 one_pos one_le_two) hLog2Pos.le
  have e2 : μ 2 = μ 2 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hLog2Pos.ne').symm
  set c := μ 2 / Real.log 2
  have key : ∀ n : ℕ, ∃ j : ℕ, j * μ 2 ≤ n * μ k ∧ n * μ k ≤ (j + 1) * μ 2 ∧
      j * Real.log 2 ≤ n * Real.log k ∧ n * Real.log k ≤ (j + 1) * Real.log 2 := fun n => by
    have h1 := Nat.pow_log_le_self 2 (pow_pos hk n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (k ^ n)).le
    set j := Nat.log 2 (k ^ n)
    have a1 := mono _ _ (by positivity) h1
    have a2 := mono _ _ (by positivity) h2
    have b1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
    have b2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
    rw [hMuPow _ _ two_pos, hMuPow _ _ hk] at a1 a2
    push_cast at a2 b1 b2
    rw [Real.log_pow, Real.log_pow] at b1 b2
    push_cast at b2
    exact ⟨j, a1, a2, b1, b2⟩
  refine le_antisymm (le_of_nat_mul_le_add_const (C := μ 2) fun n => ?_) (le_of_nat_mul_le_add_const (C := μ 2) fun n => ?_)
  · obtain ⟨j, -, a2, b1, -⟩ := key n
    have := mul_le_mul_of_nonneg_left b1 hc
    rw [e2] at a2 ⊢; linarith
  · obtain ⟨j, a1, -, -, b2⟩ := key n
    have := mul_le_mul_of_nonneg_left b2 hc
    rw [e2] at a1 ⊢; linarith

def canonicalLabelSet (m : B → ℕ) (b : B) : Finset (Fin (univ.sup m + 1)) :=
  univ.map (Fin.castLEEmb ((le_sup (mem_univ b)).trans (Nat.le_succ _) : m b ≤ univ.sup m + 1))

theorem card_canonicalLabelSet (m : B → ℕ) (b : B) : (canonicalLabelSet m b).card = m b := by simp [canonicalLabelSet]

theorem val_labelCopy_eq_of_card_eq {M' : Type} [Fintype M'] [Nonempty M] [Nonempty M'] (node : A → B) (pos : A → P)
    {choices : B → Finset M} {targetChoices : B → Finset M'} (h : ∀ b, (choices b).card = (targetChoices b).card) :
    ψ.val (component2 node choices) pos = ψ.val (component2 node targetChoices) pos :=
  val_eq_of_mutual_local_restrictions ψ (labelCopy_le_of_card_le node pos fun b =>
      (h b).le) (labelCopy_le_of_card_le node pos fun b => (h b).ge)

theorem val_labelCopy_eq_sum (node : A → B) (pos : A → P) {choices : B → Finset M} (hM : ∀ b, (choices b).Nonempty) :
    ψ.val (component2 node choices) pos = ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (choices b).card := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨b₀⟩⟩
  · rw [sum_of_isEmpty]
    refine le_antisymm ((val_mono2 ψ ?_).trans (val_scalarFamily ψ 1 Empty.elim).le) (nonneg2 ..)
    refine LocallyRestricts.of_grade_equiv_and_local_kernel (fun b => isEmptyElim b) (fun _ _ => id) (fun _ _ _ =>
        1) Loc.one2 fun z w x => ?_
    have : IsEmpty A := node.isEmpty
    simp [component2, applyKernel, scalarFamily, StructuralData.trivialGrading]
  have : Nonempty M := ⟨(hM b₀).choose⟩
  let lam : (B → ℕ) → ℝ := fun m => ψ.val (component2 node (canonicalLabelSet m)) pos
  have ne : ∀ {m : B → ℕ}, (∀ b, 0 < m b) → component2 node (canonicalLabelSet m) ≠ 0 := fun h =>
    labelCopy_ne_zero node fun b => card_pos.1 (by rw [card_canonicalLabelSet]; exact h b)
  have mul : ∀ m m' : B → ℕ, (∀ b, 0 < m b) → (∀ b, 0 < m' b) → lam (m * m') = lam m + lam m' := fun m m' h h' => by
    rw [← ψ.mul pos (ne h) (ne h'), ← val_eq_of_mutual_local_restrictions ψ (labelCopy_prod_tensor_equiv ..).1
        (labelCopy_prod_tensor_equiv ..).2]
    exact val_labelCopy_eq_of_card_eq ψ node pos fun b => by simp [card_canonicalLabelSet]
  have mono : ∀ m m' : B → ℕ, m ≤ m' → lam m ≤ lam m' := fun m m' h =>
    val_mono2 ψ (labelCopy_le_of_card_le node pos fun b => by simpa only [card_canonicalLabelSet] using h b)
  have pos1 : ∀ (b : B) (k : ℕ), 0 < k → ∀ b', 0 < Pi.mulSingle (M := fun _ => ℕ) b k b' := fun b k hk b' => by
    rw [Pi.mulSingle_apply]; split_ifs; exacts [hk, one_pos]
  have single : ∀ b k, 0 < k → lam (Pi.mulSingle b k) =
      ψ.I b (fun a : {a // node a = b} => pos a) * Real.log k := fun b k hk => by
    have := monotone_mul_add_eq_log (fun k => lam (Pi.mulSingle b k))
      (fun a a' ha ha' => by rw [Pi.mulSingle_mul]; exact mul _ _ (pos1 b a ha) (pos1 b a' ha'))
      (fun a a' _ h => mono _ _ (Pi.mulSingle_le_mulSingle.2 h)) hk
    rw [this, GradedValuation.I, val_eq_of_mutual_local_restrictions ψ (binaryCopy_le_labelCopy node pos b)
        (labelCopy_le_binaryCopy node pos b)]
    congr 2
    refine val_labelCopy_eq_of_card_eq ψ node pos fun b' => ?_
    rw [card_canonicalLabelSet, Pi.mulSingle_apply, binaryLabelSet]
    split_ifs <;> simp
  have all : ∀ (m : B → ℕ), (∀ b, 0 < m b) → ∀ s : Finset B,
      lam (∏ b ∈ s, Pi.mulSingle b (m b)) = ∑ b ∈ s, lam (Pi.mulSingle b (m b)) := fun m hm s => by
    induction s using Finset.induction_on with
    | empty =>
      have := mul 1 1 (fun _ => one_pos) fun _ => one_pos
      rw [mul_one] at this
      rw [prod_empty, sum_empty]; linarith
    | insert b s hb ih =>
      rw [prod_insert hb, sum_insert hb, mul _ _ (pos1 b _ (hm b)), ih]
      intro b'
      rw [Finset.prod_apply]
      exact prod_pos fun i _ => pos1 i _ (hm i) b'
  have := all (fun b => (choices b).card) (fun b => card_pos.2 (hM b)) univ
  rw [Finset.univ_prod_mulSingle] at this
  rw [val_labelCopy_eq_of_card_eq ψ node pos fun b => (card_canonicalLabelSet (fun b => (choices b).card) b).symm]
  exact this.trans (sum_congr rfl fun b _ => single b _ (card_pos.2 (hM b)))

theorem val_attach_eq_add_sum {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (choices : B → Finset M) (hM : ∀ b, (choices b).Nonempty) :
    ψ.val (T.attachLabels node choices) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (choices b).card := by
  rw [val_eq_of_mutual_local_restrictions ψ (attachLabels_le_outerProduct ..) (outerProduct_le_attachLabels ..),
      val_gradedOuterProduct ψ h0 (labelCopy_ne_zero node hM), val_labelCopy_eq_sum ψ node pos hM]

theorem nodeCost_nonneg (b : B) (pos : A → P) : 0 ≤ ψ.I b pos := div_nonneg (nonneg2 ..) (Real.log_pos one_lt_two).le

theorem nodeCost_comp_le {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos := by
  classical
  refine div_le_div_of_nonneg_right (val_mono2 ψ ?_) (Real.log_pos one_lt_two).le
  refine LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ => id) (fun _ _ _ => 1) (Loc.abelianProd univ
    (L := fun a (x' : A' → Bool) (x : A → Bool) => if x' a = x (f a) then (1 : ℚ) else 0) fun a _ =>
    DependsOnlyOnLabel.compare_of_coordinate_dependence (p := pos (f a)) fun x x' _ _ h h' => by simp only [h a rfl,
        h' (f a) rfl]) fun z w x => ?_
  simp only [applyKernel, prod_const_one, one_mul, Equiv.refl_apply]
  rw [sum_eq_single (fun _ => z b) (fun x' _ hx => ?_) (by simp)]
  · simp only [StructuralData.binaryCopy, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one,
      implies_true, and_true]
    exact ite_eq_of_iff and_comm
  · rw [StructuralData.binaryCopy, ite_eq_right fun h => hx (funext h.2), mul_zero]

theorem nodeCost_comp_surjective {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) {f : A' → A}
    (hf : Function.Surjective f) : ψ.I b (pos ∘ f) = ψ.I b pos := by
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine le_antisymm (nodeCost_comp_le ψ b pos f) ?_
  have := nodeCost_comp_le ψ b (pos ∘ f) g
  rwa [Function.comp_assoc, hg.comp_eq_id, Function.comp_id] at this

theorem g_le_nodeCost {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos := by
  rcases isEmpty_or_nonempty A with _ | ⟨⟨a₀⟩⟩
  · rw [TensorValuation.g, F.preservesRelation2 _ _ fun u => isEmptyElim u, zero_div]
    exact nodeCost_nonneg ..
  refine div_le_div_of_nonneg_right ((hF _ pos).symm.trans_le ?_) (Real.log_pos one_lt_two).le
  have : diagonalIndicator (A := Bool) (univ : Finset A) = (StructuralData.binaryCopy b A).weightedContraction (fun _ _ =>
      ()) fun _ _ => 1 := by
    funext x
    simp only [StructuralData.weightedContraction, prod_const_one, one_mul]
    rw [sum_eq_single (Pi.single b (x a₀)) (fun z _ hz => ?_) (by simp)]
    · simp only [diagonalIndicator, StructuralData.binaryCopy, mem_univ, forall_const, Pi.single_eq_same]
      exact ite_eq_of_iff ⟨fun h => ⟨fun b' hb => Pi.single_eq_of_ne hb _, fun a => h a a₀⟩,
        fun h u v => (h.2 u).trans (h.2 v).symm⟩
    · refine ite_eq_right fun h => hz (funext fun b' => ?_)
      by_cases hb : b' = b
      · rw [hb, Pi.single_eq_same, h.2 a₀]
      · rw [Pi.single_eq_of_ne hb, h.1 b' hb]; rfl
  rw [this]
  exact height_le_pow_mul_sum ..

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
