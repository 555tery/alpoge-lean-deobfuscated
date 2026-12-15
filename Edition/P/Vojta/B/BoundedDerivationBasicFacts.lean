/- Reading edition
Proves that bounded vertical derivations number at most the transcendence degree, preserve
algebraic size up to G, have bounded coefficients, and extend to bounded spanning families
cut out by linear conditions.
-/

module

public import P.Vojta.E.ExplicitIntermediateStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria.Assumptions2
open Fintype (card)

private theorem algOfSize_mono6 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_zero6 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simp [MvPolynomial.support_X]
    exact Nat.one_le_two_pow

private theorem le_lift_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g ≤ G' g ∧ G g ≤ G' g ∧ G (G g) ≤ G' g :=
  ⟨(hG.1.le_growth_iterate 99 g).trans (hG.2 g),
    (hG.1.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl).trans (hG.2 g),
    (hG.1.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl).trans (hG.2 g)⟩

private theorem derivation_finset_sum_smul_apply {K ι : Type} [Field K] [CharZero K] (s : Finset ι) (c : ι → K)
    (v : ι → Derivation ℚ K K) (x : K) : (∑ a ∈ s, c a • v a) x = ∑ a ∈ s, c a * v a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply,
      smul_eq_mul]

variable (X : GaussianRayAgreement)

private abbrev independentFieldOfSize2 (g : ℕ) (hS : X.Size2 g) : IndependentParameterField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hS.indep }

private theorem derivation_eq_zero_of_vanishing (hV : DerivationBasisExpansion) (d : Derivation ℚ X.K X.K)
    (hκ : ∀ x ∈ X.κ, d x = 0) (hT : ∀ i, d (X.T i) = 0) : d = 0 := by
  rw [hV X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ d hκ]
  simp [hT]

private theorem dual_combination_vanish_base (w : Fin X.s → X.K) : ∀ x ∈ X.κ, (∑ j, w j • X.D j) x = 0 := by
  intro x hx
  rw [derivation_finset_sum_smul_apply]
  simp [X.vertical _ x hx]

private theorem sum_smul_derivation_apply_T (w : Fin X.s → X.K) (i : Fin X.s) : (∑ j, w j • X.D j) (X.T i) = w i := by
  rw [derivation_finset_sum_smul_apply]
  simp [X.dual]

private theorem eq_zero_of_values_on_basis (hV : DerivationBasisExpansion) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hWitness : LinearIndependent X.K v) (c : κ → X.K)
    (hc : ∀ i, ∑ a, c a * v a (X.T i) = 0) : c = 0 := by
  have h0 : ∑ a, c a • v a = 0 := derivation_eq_zero_of_vanishing X hV _
    (fun x hx => by rw [derivation_finset_sum_smul_apply]; simp [hκ _ x hx]) (fun i => by rw [derivation_finset_sum_smul_apply]; exact hc i)
  funext a
  exact Fintype.linearIndependent_iff.1 hWitness c h0 a

private theorem card_le_of_linearIndependent_derivations2 (hV : DerivationBasisExpansion) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hκ : ∀ a, ∀ x ∈ X.κ, v a x = 0) (hWitness : LinearIndependent X.K v) : card κ ≤ X.s := by
  let L : Derivation ℚ X.K X.K →ₗ[X.K] (Fin X.s → X.K) :=
    { toFun := fun d i => d (X.T i)
      map_add' := fun d e => by ext i; simp
      map_smul' := fun c d => by ext i; simp }
  have hL : LinearIndependent X.K (L ∘ v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h := eq_zero_of_values_on_basis X hV v hκ hWitness c (fun i => by
      have := congrFun hc i
      simpa [L, Finset.sum_apply] using this)
    exact fun a => congrFun h a
  simpa using hL.fintype_card_le_finrank

private theorem alg_of_size_derivation_apply {G : ℕ → ℕ} (hL : Size2.BoxEstimates G) {g : ℕ} (hS : X.Size2 g) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (hVanish : X.IndependentVerticalDerivations g v) (a : κ) (f : X.K) (hf : AlgOfSize2 g X.y f) :
    AlgOfSize2 (G g) X.y (v a f) := by
  have hS' : ArithmeticCore.V.Vojta.Field.Sized2 g X.toDerivationFrame X.y X.c X.w := hS
  have hcard := hS'.card_le
  have h1 : card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  refine hL.2.2.2.2.2.2.2.1 (independentFieldOfSize2 X g hS) g (v a) f ⟨h1, h1, ?_⟩ hf
  rintro (k | i)
  · have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS'.base]
      exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
    show AlgOfSize2 g X.y (v a (X.c (X.j k)))
    rw [hVanish.1 a _ hmem]
    have : 0 < card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    exact algOfSize_zero6 _ (by omega)
  · exact hVanish.2.2 a i

private theorem algOfSize_coeff_of_derivation_values {G : ℕ → ℕ} (hV : DerivationBasisExpansion) (hC : Size2.BoundedLinearSystemSolution G) {g : ℕ} (hS : X.Size2 g)
    {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K) (hVanish : X.IndependentVerticalDerivations g v) (c : κ → X.K)
    (hc : ∀ i, AlgOfSize2 g X.y ((∑ a, c a • v a) (X.T i))) (a : κ) : AlgOfSize2 (G g) X.y (c a) := by
  have hS' : ArithmeticCore.V.Vojta.Field.Sized2 g X.toDerivationFrame X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  have hle : card κ ≤ g := (card_le_of_linearIndependent_derivations2 X hV v hVanish.1 hVanish.2.1).trans hsg
  obtain ⟨c', hc', heq⟩ := hC (independentFieldOfSize2 X g hS) g ⊤ (Fin X.s) κ (fun i a => v a (X.T i))
    (fun i => (∑ a, c a • v a) (X.T i)) hle
    (fun i => ⟨⟨IntermediateField.mem_top, hc i⟩, fun a => ⟨IntermediateField.mem_top, hVanish.2.2 a i⟩⟩)
    ⟨c, fun i => by rw [derivation_finset_sum_smul_apply]; simp only [mul_comm]⟩
  have h : c - c' = 0 := eq_zero_of_values_on_basis X hV v hVanish.1 hVanish.2.1 _ (fun i => by
    have h := heq i
    rw [derivation_finset_sum_smul_apply] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← h]
    simp only [mul_comm])
  rw [sub_eq_zero.1 h]
  exact (hc' a).2

private theorem exists_free_coordinates_of_linear_system {K μ : Type} [Field K] {s : ℕ} (A : μ → Fin s → K) :
    ∃ F : Finset (Fin s), (∀ t : Fin s → K, ∃ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) ∧
      ∀ f ∈ F, x f = t f) ∧
      ∀ x : Fin s → K, (∀ m, ∑ i, A m i * x i = 0) → (∀ f ∈ F, x f = 0) → x = 0 := by
  classical
  let P : Finset (Fin s) → Prop := fun F => ∀ t : Fin s → K, ∃ x : Fin s → K,
    (∀ m, ∑ i, A m i * x i = 0) ∧ ∀ f ∈ F, x f = t f
  have hP0 : P ∅ := fun t => ⟨0, fun m => by simp, by simp⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter P) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hP0⟩⟩
  have hPAux2 : P F := (Finset.mem_filter.1 hF).2
  refine ⟨F, hPAux2, fun x hx h0 => ?_⟩
  by_contra hNonzero
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  have haiAux : i ∉ F := fun h => hi (h0 i h)
  have hPi : P (insert i F) := by
    intro t
    obtain ⟨w, hw, hStruct⟩ := hPAux2 t
    refine ⟨w + ((t i - w i) / x i) • x, fun m => ?_, fun f hf => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hw m, zero_add]
      simp_rw [mul_left_comm (A m _)]
      rw [← Finset.mul_sum, hx m, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hi]
        ring
      · simp [hStruct f hf, h0 f hf]
  have := hmax (insert i F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hPi⟩)
  rw [Finset.card_insert_of_notMem haiAux] at this
  omega

private theorem exists_derivation_kernel_basis {G G' : ℕ → ℕ} (hV : DerivationBasisExpansion) (hG : Lift G G') (hL : Size2.BoxEstimates G)
    (hC : Size2.BoundedLinearSystemSolution G) {g : ℕ} (hS : X.Size2 g) {κ : Type} [Fintype κ] (v : κ → Derivation ℚ X.K X.K)
    (hVanish : X.IndependentVerticalDerivations g v) (μ : Type) (A : μ → Fin X.s → X.K) (hA : ∀ m i, AlgOfSize2 g X.y (A m i))
    (hvAux7 : ∀ m a, ∑ i, A m i * v a (X.T i) = 0) :
    ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.IndependentVerticalDerivations (G' g) (Sum.elim v u) ∧
      ∀ d : Derivation ℚ X.K X.K, d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔
        (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0 := by
  classical
  have hS' : ArithmeticCore.V.Vojta.Field.Sized2 g X.toDerivationFrame X.y X.c X.w := hS
  have hsg : X.s ≤ g := by have := hS'.card_le; omega
  obtain ⟨hGOne, hGSq, hGCube⟩ := le_lift_bounds hG g
  have hgLe : g ≤ G g := (hG.1.lowerTail g).le
  obtain ⟨F, hsurj, hinj⟩ := exists_free_coordinates_of_linear_system A
  have hw : ∀ f : F, ∃ w : Fin X.s → X.K, (∀ j, AlgOfSize2 (G (G g)) X.y (w j)) ∧
      (∀ m, ∑ i, A m i * w i = 0) ∧ ∀ f' : F, w f' = if f' = f then 1 else 0 := by
    intro f
    have hT := hS'.size.2.2 (f : Fin X.s)
    have hint := (hL.1 (independentFieldOfSize2 X g hS) g _ _ hT hT).2.2.2.2.2
    have h0 : AlgOfSize2 (G g) X.y (0 : X.K) := by simpa using hint 0 (by simp)
    have h1 : AlgOfSize2 (G g) X.y (1 : X.K) := by simpa using hint 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    obtain ⟨x, hx, hxF⟩ := hsurj (fun i => if i = (f : Fin X.s) then 1 else 0)
    obtain ⟨c, hc, hcEq5⟩ := hC (independentFieldOfSize2 X g hS) (G g) ⊤ (μ ⊕ F) (Fin X.s)
      (Sum.elim A fun f' i => if i = (f' : Fin X.s) then 1 else 0)
      (Sum.elim 0 fun f' => if f' = f then 1 else 0)
      (by simp only [Fintype.card_fin]; omega)
      (by
        rintro (m | f')
        · exact ⟨⟨IntermediateField.mem_top, h0⟩,
            fun j => ⟨IntermediateField.mem_top, algOfSize_mono6 hgLe (hA m j)⟩⟩
        · refine ⟨⟨IntermediateField.mem_top, ?_⟩, fun j => ⟨IntermediateField.mem_top, ?_⟩⟩ <;>
            dsimp only [Sum.elim_inr] <;> split_ifs <;> assumption)
      ⟨x, by
        rintro (m | f')
        · simpa using hx m
        · simp [hxF _ f'.2]⟩
    exact ⟨c, fun j => (hc j).2, fun m => by simpa using hcEq5 (.inl m),
      fun f' => by simpa using hcEq5 (.inr f')⟩
  choose w hwAlg hwW hStruct using hw
  let U : F → Derivation ℚ X.K X.K := fun f => ∑ j, w f j • X.D j
  have hUVanish : ∀ f, ∀ x ∈ X.κ, U f x = 0 := fun f => dual_combination_vanish_base X (w f)
  have hUT : ∀ f i, U f (X.T i) = w f i := fun f => sum_smul_derivation_apply_T X (w f)
  let Q : Submodule X.K (Derivation ℚ X.K X.K) :=
    { carrier := {d | (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0}
      add_mem' := by
        rintro d e ⟨hBasicBound, hDistLe5⟩ ⟨he1, hESq⟩
        refine ⟨fun x hx => by simp [hBasicBound x hx, he1 x hx], fun m => ?_⟩
        simp only [Derivation.add_apply, mul_add, Finset.sum_add_distrib, hDistLe5 m, hESq m, add_zero]
      zero_mem' := ⟨fun x _ => by simp, fun m => by simp⟩
      smul_mem' := by
        rintro c d ⟨hBasicBound, hDistLe5⟩
        refine ⟨fun x hx => by simp [hBasicBound x hx], fun m => ?_⟩
        simp only [Derivation.smul_apply, smul_eq_mul]
        simp_rw [mul_left_comm (A m _)]
        rw [← Finset.mul_sum, hDistLe5 m, mul_zero] }
  let t₀ : Set (Derivation ℚ X.K X.K) := Set.range v ∪ Set.range U
  have hSubsetQ : t₀ ⊆ Q := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩)
    · exact ⟨hVanish.1 a, fun m => hvAux7 m a⟩
    · exact ⟨hUVanish f, fun m => by simp only [hUT]; exact hwW f m⟩
  have hSizeAll4 : ∀ d ∈ t₀, ∀ i, AlgOfSize2 (G' g) X.y (d (X.T i)) := by
    rintro d (⟨a, rfl⟩ | ⟨f, rfl⟩) i
    · exact algOfSize_mono6 hGOne (hVanish.2.2 a i)
    · rw [hUT]
      exact algOfSize_mono6 hGCube (hwAlg f i)
  have hInjective16 : Function.Injective v := hVanish.2.1.injective
  obtain ⟨b, hbt, hsb, htBound5, hb⟩ := exists_linearIndepOn_id_extension
    ((linearIndepOn_id_range_iff hInjective16).2 hVanish.2.1) (Set.subset_union_left : Set.range v ⊆ t₀)
  have hfin : (b \ Set.range v).Finite :=
    ((Set.finite_range v).union (Set.finite_range U)).subset (Set.sdiff_subset.trans hbt)
  let e := hfin.toFinset.equivFin.symm
  let u : Fin hfin.toFinset.card → Derivation ℚ X.K X.K := fun k => (e k : Derivation ℚ X.K X.K)
  have hu : ∀ k, u k ∈ b \ Set.range v := fun k => hfin.mem_toFinset.1 (e k).2
  have hInjU : Function.Injective u := fun k l h => e.injective (Subtype.ext h)
  have hrange : Set.range (Sum.elim v u) = b := by
    rw [Set.Sum.elim_range]
    have : Set.range u = b \ Set.range v := by
      ext d
      constructor
      · rintro ⟨k, rfl⟩
        exact hu k
      · intro hd
        exact ⟨e.symm ⟨d, hfin.mem_toFinset.2 hd⟩, by simp [u]⟩
    rw [this, Set.union_sdiff_cancel hsb]
  have hInjective : Function.Injective (Sum.elim v u) :=
    hInjective16.sumElim hInjU (fun a k h => (hu k).2 ⟨a, h⟩)
  have hli : LinearIndependent X.K (Sum.elim v u) := (linearIndepOn_id_range_iff hInjective).1 (by rw [hrange]; exact hb)
  have hSpan : Submodule.span X.K (Set.range (Sum.elim v u)) = Submodule.span X.K t₀ := by
    rw [hrange]
    exact le_antisymm (Submodule.span_mono hbt) (Submodule.span_le.2 htBound5)
  have hmem : ∀ a, Sum.elim v u a ∈ t₀ := fun a => hbt (hrange.subset (Set.mem_range_self a))
  refine ⟨_, u, ⟨fun a x hx => (hSubsetQ (hmem a)).1 x hx, hli, fun a i => hSizeAll4 _ (hmem a) i⟩, fun d => ?_⟩
  rw [hSpan]
  constructor
  · intro hd
    exact Submodule.span_le.2 hSubsetQ hd
  · rintro ⟨hBasicBound, hDistLe5⟩
    have hExp : d = ∑ f : F, d (X.T f) • U f := by
      rw [← sub_eq_zero]
      have hy := hinj (fun i => (d - ∑ f : F, d (X.T f) • U f) (X.T i)) (fun m => ?_) (fun f hf => ?_)
      · refine derivation_eq_zero_of_vanishing X hV _ (fun x hx => ?_) (fun i => congrFun hy i)
        simp [hBasicBound x hx, hUVanish _ x hx]
      · simp only [Derivation.sub_apply, derivation_finset_sum_smul_apply, hUT, mul_sub, Finset.sum_sub_distrib, hDistLe5 m,
          zero_sub, neg_eq_zero]
        simp_rw [Finset.mul_sum, mul_left_comm (A m _)]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hwW _ m, mul_zero, Finset.sum_const_zero]
      · have h := fun f' : F => hStruct f' ⟨f, hf⟩
        simp only at h
        simp [hUT, h]
    rw [hExp]
    exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩))

theorem bounded_derivation_facts_holds : BoundedDerivationStatement := by
  intro hV G G' hG hL hC X g κ _ v hS hVanish
  exact ⟨card_le_of_linearIndependent_derivations2 X hV v hVanish.1 hVanish.2.1,
    fun a f hf => algOfSize_mono6 (le_lift_bounds hG g).2.1 (alg_of_size_derivation_apply X hL hS v hVanish a f hf),
    fun c hc a => algOfSize_mono6 (le_lift_bounds hG g).2.1 (algOfSize_coeff_of_derivation_values X hV hC hS v hVanish c hc a),
    fun μ A hA hvAux7 => exists_derivation_kernel_basis X hV hG hL hC hS v hVanish μ A hA hvAux7⟩

end ArithmeticCore.V.Main7.stages2
