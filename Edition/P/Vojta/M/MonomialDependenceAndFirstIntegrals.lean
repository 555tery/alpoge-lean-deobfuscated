/- Reading edition
Uses constant coefficient relations among coordinate monomials to extract algebraically
independent first integrals when no suitable monomial family is independent over the
constants.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria.Assumptions2 ArithmeticCore.V.Main7
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2 IndependentOverConstants)

section Word
variable {K : Type} [Field K] [CharZero K]

private theorem iterated_derivation_succ {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    generated_app u x = u 0 (generated_app (fun j => u j.succ) x) := by
  simp [generated_app, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

private theorem iterated_derivation_mul_constant {m : ℕ} (u : Fin m → Derivation ℚ K K) {c : K} (hc : ∀ j, u j c = 0)
    (x : K) :
    generated_app u (c * x) = c * generated_app u x := by
  induction m with
  | zero => simp [generated_app]
  | succ m ih =>
    rw [iterated_derivation_succ, iterated_derivation_succ, ih (fun j => u j.succ) (fun j => hc _), Derivation.leibniz, hc 0]
    simp

private theorem constant_relation_iterated_derivation {r m : ℕ} (v : Fin r → Derivation ℚ K K) (a : Fin m → Fin r)
    {τ : Type} [Fintype τ] (c x : τ → K) (hc : ∀ l b, v b (c l) = 0) (h : ∑ l, c l * x l = 0) :
    ∑ l, c l * generated_app (v ∘ a) (x l) = 0 := by
  have h' := congrArg (generated_app (v ∘ a)) h
  rw [map_sum, map_zero] at h'
  rw [← h']
  exact Finset.sum_congr rfl fun l _ => (iterated_derivation_mul_constant (v ∘ a) (fun j => hc l (a j)) (x l)).symm

omit [CharZero K] in
private theorem monomial_relation_coeffs_eq_zero {R : Type} [CommRing R] [Algebra R K] {n k : ℕ} {t : Fin n → K}
    (ht : AlgebraicIndependent R t) (c : (Fin n → Fin k) → R)
    (h : ∑ l, algebraMap R K (c l) * power2 t l = 0) : c = 0 := by
  classical
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l =>
    Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' e
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun e j)
  let P : MvPolynomial (Fin n) R := ∑ l, MvPolynomial.monomial (f l) (c l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← h]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, power2]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have e := congrArg (fun p : MvPolynomial (Fin n) R => p.coeff (f l)) hP0
  simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] using e

end Word

private theorem nonempty_fin_embedding_of_le_ncard {α : Type} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : n ≤ S.ncard) :
    Nonempty (Fin n ↪ S) := by
  have : Finite S := hS
  have := Fintype.ofFinite S
  refine Function.Embedding.nonempty_of_card_le ?_
  rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]


private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize2 a y x) (hab : a ≤ b) : AlgOfSize2 b y x := by
  obtain ⟨H, hHNonneg, ⟨hIndexWeightEq, hsum⟩, hRealization⟩ := h
  exact ⟨H, hHNonneg, ⟨hIndexWeightEq.trans hab, hsum.trans (Nat.pow_le_pow_right two_pos hab)⟩, hRealization⟩

private theorem size_mono22 {X : GaussianRayAgreement} {a b : ℕ} (h : X.Size2 a) (hab : a ≤ b) : X.Size2 b := by
  have h' : Sized2 a X.toDerivationFrame X.y X.c X.w := h
  exact ⟨h'.indep, h'.base, h'.top, h'.card_le.trans hab, fun j => alg_of_size_mono2 (h'.size.1 j) hab,
    fun l => alg_of_size_mono2 (h'.size.2.1 l) hab, fun i => alg_of_size_mono2 (h'.size.2.2 i) hab⟩

private theorem derivation_count_le_trdeg (expansion : DerivationBasisExpansion) (X : GaussianRayAgreement) {g r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hWitness : X.IndependentVerticalDerivations g v) : r ≤ X.s := by
  classical
  have hSpan : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (hWitness.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v hWitness.2.1 _ hSpan
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) :=
    h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

private theorem exists_independent_relation_coeffs (X : GaussianRayAgreement) {r k : ℕ} (hrs : r ≤ X.s) {σ : Type} [Finite σ]
    (Z : σ → X.K) (hrel : ∀ i : Fin (r + 1) → Fin X.s, ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧
      (∀ l, c l ∈ Set.range Z) ∧ ∑ l, c l * power2 (X.T ∘ i) l = 0) :
    ∃ t : Fin (X.s - r) → X.K, AlgebraicIndependent X.κ t ∧ ∀ j, t j ∈ Set.range Z := by
  classical
  obtain ⟨u, hu⟩ := (AlgebraicIndependent.matroid X.κ X.K).exists_isBasis (Set.range Z)
  obtain ⟨hui, hInvAux7, huMax⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 hu
  have huFinite : u.Finite := (Set.finite_range Z).subset hInvAux7
  by_cases hcard : X.s - r ≤ u.ncard
  · obtain ⟨e⟩ := nonempty_fin_embedding_of_le_ncard huFinite hcard
    exact ⟨fun j => (e j : X.K), hui.comp e e.injective, fun j => hInvAux7 (e j).2⟩
  exfalso
  push Not at hcard
  have halg : Algebra.IsAlgebraic (Algebra.adjoin X.κ (u ∪ Set.range X.T)) X.K := by
    have hT := X.basis.isAlgebraic
    exact ⟨fun a => (hT.isAlgebraic a).adjoin_of_forall_isAlgebraic
      (fun x hx => absurd (Set.subset_union_right hx.1) hx.2)⟩
  obtain ⟨B, huB, hSubBase, hB⟩ :=
    exists_isTranscendenceBasis_between u (u ∪ Set.range X.T) Set.subset_union_left hui
  have hBCard : Cardinal.mk B = X.s := by
    rw [hB.cardinalMk_eq_trdeg, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hFinite6 : B.Finite := Cardinal.lt_aleph0_iff_set_finite.1 (hBCard ▸ Cardinal.natCast_lt_aleph0)
  have hB5 : B.ncard = X.s := by
    rw [← Nat.card_coe_set_eq, Nat.card, hBCard, Cardinal.toNat_natCast]
  have hdiff : r + 1 ≤ (B \ u).ncard := by
    rw [Set.ncard_sdiff huB huFinite, hB5]
    omega
  obtain ⟨e⟩ := nonempty_fin_embedding_of_le_ncard (S := B \ u) hFinite6.sdiff hdiff
  have hT : ∀ j, ∃ i, X.T i = (e j : X.K) := fun j => by
    obtain ⟨h1, h2⟩ := (e j).2
    rcases hSubBase h1 with h | ⟨i, hi⟩
    · exact absurd h h2
    · exact ⟨i, hi⟩
  choose i hi using hT
  let F : Fin (r + 1) ⊕ u → B := Sum.elim (fun j => ⟨e j, (e j).2.1⟩) (Set.inclusion huB)
  have hF : Function.Injective F := by
    rintro (j | x) (j' | x') h <;> have h' := congrArg Subtype.val h <;>
      simp only [F, Sum.elim_inl, Sum.elim_inr, Set.coe_inclusion] at h'
    · exact congrArg Sum.inl (e.injective (Subtype.ext h'))
    · exact absurd (show (e j : X.K) ∈ u from h' ▸ x'.2) (e j).2.2
    · exact absurd (show (e j' : X.K) ∈ u from h'.symm ▸ x.2) (e j').2.2
    · exact congrArg Sum.inr (Subtype.ext h')
  have hind : AlgebraicIndependent X.κ (Sum.elim (X.T ∘ i) (fun x : u => (x : X.K))) := by
    have h := hB.1.comp F hF
    convert h using 1
    funext p
    rcases p with j | x
    · simp [F, hi]
    · simp [F]
  have ht := (AlgebraicIndependent.sumElim_iff.1 hind).2
  generalize hR : Set.range (fun x : u => (x : X.K)) = R at ht
  have hEachNondegenerate : R = u := hR ▸ Subtype.range_coe
  subst hEachNondegenerate
  have ht' := ht.subalgebraAlgebraicClosure
  obtain ⟨c, hc0, hCardAux8, hSumNonneg24⟩ := hrel i
  have hmem : ∀ l, c l ∈ Subalgebra.algebraicClosure (Algebra.adjoin X.κ R) X.K :=
    fun l => huMax _ (hCardAux8 l)
  apply hc0
  have h0 := monomial_relation_coeffs_eq_zero ht' (fun l => ⟨c l, hmem l⟩) hSumNonneg24
  funext l
  exact congrArg Subtype.val (congrFun h0 l)


private theorem bounded_relation_of_monomial_dependence {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (hGAuxProp : IteratedDerivationSizeBound G)
    (short : GeneralizedWronskianCriterion) (X : GaussianRayAgreement) {r g k : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    (hX : X.Size2 g) (hWitness : X.IndependentVerticalDerivations g v) (hk : k ≤ g) (hrs : r ≤ X.s) (i : Fin (r + 1) → Fin X.s)
    (hi : ¬ IndependentOverConstants v (power2 (k := k) (X.T ∘ i))) :
    ∃ c : (Fin (r + 1) → Fin k) → X.K, c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧
      ∑ l, c l * power2 (X.T ∘ i) l = 0 ∧ ∀ l, AlgOfSize2 (G^[7] g) X.y (c l) := by
  classical
  set x : (Fin (r + 1) → Fin k) → X.K := power2 (k := k) (X.T ∘ i) with hxDef
  let P : ((Fin (r + 1) → Fin k) → X.K) → Prop := fun c =>
    c ≠ 0 ∧ (∀ l b, v b (c l) = 0) ∧ ∑ l, c l * x l = 0
  have hex : ∃ n, ∃ c, P c ∧ (Finset.univ.filter fun l => c l ≠ 0).card = n := by
    unfold IndependentOverConstants at hi
    push Not at hi
    obtain ⟨c, hcc, hcs, hc0⟩ := hi
    exact ⟨_, c, ⟨hc0, hcc, hcs⟩, rfl⟩
  obtain ⟨c, ⟨hc0, hcc, hcs⟩, hcard⟩ := Nat.find_spec hex
  have hMin2 : ∀ c', P c' → Nat.find hex ≤ (Finset.univ.filter fun l => c' l ≠ 0).card :=
    fun c' hc' => Nat.find_min' hex ⟨c', hc', rfl⟩
  obtain ⟨l₀, hCoeffNe7⟩ := Function.ne_iff.1 hc0
  have hl₀ : c l₀ ≠ 0 := hCoeffNe7
  set d : (Fin (r + 1) → Fin k) → X.K := fun l => c l * (c l₀)⁻¹ with hd
  have hdc : ∀ l b, v b (d l) = 0 := fun l b => by
    simp [hd, Derivation.leibniz, Derivation.leibniz_inv, hcc]
  have hdNonneg : d l₀ = 1 := mul_inv_cancel₀ hl₀
  have hds : ∑ l, d l * x l = 0 := by
    have e : ∑ l, d l * x l = (∑ l, c l * x l) * (c l₀)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by simp only [hd]; ring
    rw [e, hcs, zero_mul]
  have hDetNe5 : ∀ l, d l ≠ 0 ↔ c l ≠ 0 := fun l => by simp [hd, hl₀]
  let p : (Fin (r + 1) → Fin k) → Prop := fun l => d l ≠ 0 ∧ l ≠ l₀
  let x' : {l // p l} → X.K := fun l => x l
  have hind : IndependentOverConstants v x' := by
    intro e hec exists_integer_log_deriv_relation
    by_contra hNonzero
    let e' : (Fin (r + 1) → Fin k) → X.K := fun l => if h : p l then e ⟨l, h⟩ else 0
    have hsum : ∑ l, e' l * x l = ∑ l : {l // p l}, e l * x' l := by
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun l => e' l * x l)]
      have h2 : ∑ l : {l // ¬ p l}, e' l * x l = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [e', l.2]
      rw [h2, add_zero]
      exact Finset.sum_congr rfl fun l _ => by simp [e', l.2, x']
    have hP : P e' := by
      refine ⟨?_, fun l b => ?_, hsum.trans exists_integer_log_deriv_relation⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hNonzero
        intro h0
        apply hl
        have := congrFun h0 l.1
        simpa [e', l.2] using this
      · by_cases h : p l
        · simp only [e', h, dite_true]
          exact hec _ b
        · simp only [e', h, dite_false, map_zero]
    have hlt : (Finset.univ.filter fun l => e' l ≠ 0).card < Nat.find hex := by
      calc (Finset.univ.filter fun l => e' l ≠ 0).card
          ≤ ((Finset.univ.filter fun l => c l ≠ 0).erase l₀).card := by
            refine Finset.card_le_card fun l hl => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
            have hp : p l := by
              by_contra h
              exact hl (by simp [e', h])
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hp.2, (hDetNe5 l).1 hp.1⟩
        _ < (Finset.univ.filter fun l => c l ≠ 0).card :=
            Finset.card_erase_lt_of_mem (by simp [hl₀])
        _ = Nat.find hex := hcard
    exact absurd (hMin2 e' hP) (not_le.2 hlt)
  obtain ⟨m, a, hm, hDetAux4⟩ := short X.K r {l // p l} v x' hind
  set W : Matrix {l // p l} {l // p l} X.K := Matrix.of fun b l => generated_app (v ∘ a b) (x' l) with hW
  set u : {l // p l} → X.K := fun b => generated_app (v ∘ a b) (x l₀) with hu
  have hComponents : W.mulVec (fun l : {l // p l} => d l) = -u := by
    funext b
    have h := constant_relation_iterated_derivation v (a b) d x hdc hds
    rw [← Fintype.sum_subtype_add_sum_subtype p] at h
    have h2 : ∑ l : {l // ¬ p l}, d l * generated_app (v ∘ a b) (x l) = u b := by
      rw [Fintype.sum_eq_single ⟨l₀, fun h => h.2 rfl⟩]
      · simp [hdNonneg, u]
      · intro l hl
        have h0 : d l = 0 := by
          by_contra h0
          exact l.2 ⟨h0, fun e => hl (Subtype.ext e)⟩
        simp [h0]
    rw [h2] at h
    simp only [Matrix.mulVec, dotProduct, hW, Matrix.of_apply, Pi.neg_apply]
    have h3 : ∑ l : {l // p l}, generated_app (v ∘ a b) (x' l) * d l =
        ∑ l : {l // p l}, d l * generated_app (v ∘ a b) (x l) := Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h3]
    exact eq_neg_of_add_eq_zero_left h
  have hSolution : (fun l : {l // p l} => d l) = (W.det)⁻¹ • Matrix.cramer W (-u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero hDetAux4
    rw [hComponents, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hDetAux4, one_smul]
  have hXs : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  let E : IndependentParameterField := IndependentParameterField.mk X.K (Fin X.m ⊕ Fin X.s) X.y hXs.indep
  have grading_rep : ∀ n, G (G^[n] g) = G^[n + 1] g := fun n => (Function.iterate_succ_apply' G n g).symm
  have up : ∀ {n n' : ℕ} {z : X.K}, AlgOfSize2 (G^[n] g) X.y z → n ≤ n' →
      AlgOfSize2 (G^[n'] g) X.y z :=
    fun h hn => alg_of_size_mono2 h (hG.iterate_growth_le_tower hn le_rfl)
  have hsg : X.s ≤ g := le_trans (Nat.le_add_left _ _) hXs.card_le
  have hIndexCard3 : Fintype.card (Fin (r + 1) → Fin k) ≤ G g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc k ^ (r + 1) ≤ (g + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hSubtypeCard : Fintype.card {l // p l} ≤ G g :=
    (Fintype.card_subtype_le p).trans hIndexCard3
  have hIndexWeightEq : (r + 1) * k ≤ G g :=
    calc (r + 1) * k ≤ (g + 2) * (g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (g + 2) ^ (g + 2) := by
        rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
  have hT : ∀ j, AlgOfSize2 (G^[1] g) X.y (X.T j) :=
    fun j => alg_of_size_mono2 (hXs.size.2.2 j) (hG.le_growth_iterate 1 g)
  have hx : ∀ l, AlgOfSize2 (G^[2] g) X.y (x l) := by
    intro l
    rw [← grading_rep 1]
    refine (additionLawsExistIff.2.1 E (G^[1] g) (Fin (r + 1))).1 (X.T ∘ i) (x l) (fun j => hT (i j)) ?_
    let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
    refine ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨by simp, by simpa using Nat.one_le_two_pow⟩,
      by simp, ?_⟩
    · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
      calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (l j).2.le]
        _ = (r + 1) * k := by simp
        _ ≤ G^[1] g := hIndexWeightEq
    · simp only [MvPolynomial.support_monomial, one_ne_zero, reduceIte, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [f, hxDef, power2]
  have hGenerated2 : ∀ (b : {l // p l}) (l : Fin (r + 1) → Fin k),
      AlgOfSize2 (G^[3] g) X.y (generated_app (v ∘ a b) (x l)) := by
    intro b l
    rw [← grading_rep 2]
    refine hGAuxProp X (G^[2] g) (m b) (v ∘ a b) (x l) (size_mono22 hX (hG.le_growth_iterate 2 g)) ?_ ?_ (hx l)
    · exact ((hm b).le.trans hSubtypeCard).trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
    · exact fun j => ⟨hWitness.1 _, fun t => alg_of_size_mono2 (hWitness.2.2 _ t) (hG.le_growth_iterate 2 g)⟩
  have hneg : ∀ b, AlgOfSize2 (G^[4] g) X.y ((-u) b) := by
    intro b
    rw [← grading_rep 3]
    exact (additionLawsExistIff.1 E (G^[3] g) _ _ (hGenerated2 b l₀) (hGenerated2 b l₀)).2.2.1
  have hCardAux7 : Fintype.card {l // p l} ≤ G^[4] g :=
    hSubtypeCard.trans (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl)
  have hDetSpec : AlgOfSize2 (G^[5] g) X.y W.det := by
    rw [← grading_rep 4]
    exact (additionLawsExistIff.2.1 E (G^[4] g) {l // p l}).2 W hCardAux7 fun b l =>
      up (n' := 4) (hGenerated2 b l) (by norm_num)
  have hDetAlg : ∀ l, AlgOfSize2 (G^[5] g) X.y (W.updateCol l (-u)).det := by
    intro l
    rw [← grading_rep 4]
    refine (additionLawsExistIff.2.1 E (G^[4] g) {l // p l}).2 _ hCardAux7 fun b l' => ?_
    by_cases h : l' = l
    · subst h; simpa using hneg b
    · rw [Matrix.updateCol_ne h]
      exact up (n' := 4) (hGenerated2 b l') (by norm_num)
  have hinv : AlgOfSize2 (G^[6] g) X.y (W.det)⁻¹ := by
    rw [← grading_rep 5]
    exact (additionLawsExistIff.1 E (G^[5] g) _ _ hDetSpec hDetSpec).2.2.2.1
  have hint : ∀ n : ℤ, n.natAbs ≤ 1 → AlgOfSize2 (G^[7] g) X.y (n : X.K) := by
    intro n hn
    have h := (additionLawsExistIff.1 E (G^[2] g) _ _ (hx l₀) (hx l₀)).2.2.2.2.2 n (hn.trans Nat.one_le_two_pow)
    rw [grading_rep 2] at h
    exact up h (by norm_num)
  refine ⟨d, fun h => by simpa [hdNonneg] using congrFun h l₀, hdc, hds, fun l => ?_⟩
  by_cases hl : p l
  · have e : d l = (W.det)⁻¹ * (W.updateCol ⟨l, hl⟩ (-u)).det := by
      have := congrFun hSolution ⟨l, hl⟩
      rw [Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul] at this
      exact this
    rw [e, ← grading_rep 6]
    exact (additionLawsExistIff.1 E (G^[6] g) _ _ hinv (up (n' := 6) (hDetAlg _) (by norm_num))).2.1
  · by_cases h0 : l = l₀
    · subst h0
      simpa [hdNonneg] using hint 1 le_rfl
    · have : d l = 0 := by
        by_contra h
        exact hl ⟨h, h0⟩
      simpa [this] using hint 0 (by simp)


theorem monomial_independence_or_integrals : FirstIntegralsDichotomyStep := by
  intro expansion short G G' hlift additionLawsExistIff hGAuxProp X r g k v hX hWitness hk
  by_cases h : ∃ i : Fin (r + 1) → Fin X.s, IndependentOverConstants v (power2 (k := k) (X.T ∘ i))
  · exact Or.inr h
  left
  push Not at h
  have hrs := derivation_count_le_trdeg expansion X hWitness
  choose c hc0 hcc hcs hcz using fun i =>
    bounded_relation_of_monomial_dependence hlift.1 additionLawsExistIff hGAuxProp short X hX hWitness hk hrs i (h i)
  let Z : (Fin (r + 1) → Fin X.s) × (Fin (r + 1) → Fin k) → X.K := fun p => c p.1 p.2
  obtain ⟨t, ht, htAux8⟩ := exists_independent_relation_coeffs X hrs Z
    (fun i => ⟨c i, hc0 i, fun l => ⟨(i, l), rfl⟩, hcs i⟩)
  refine ⟨X.s - r, t, Nat.sub_add_cancel hrs, ht, fun j => ?_, fun a j => ?_⟩
  · obtain ⟨⟨i, l⟩, e⟩ := htAux8 j
    rw [← e]
    exact alg_of_size_mono2 (hcz i l) (hlift.le le_rfl (by norm_num))
  · obtain ⟨⟨i, l⟩, e⟩ := htAux8 j
    rw [← e]
    exact hcc i l a


end ArithmeticCore.V.Main7.Main9
