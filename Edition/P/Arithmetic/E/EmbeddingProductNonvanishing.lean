/- Reading edition
Transports weighted polynomial spaces and Witt relation families along variable renamings
indexed by field embeddings, then combines these compatibilities to prove the
product-over-embeddings nonvanishing statement.
-/

import P.Arithmetic.W.WittLiftAuxiliaryStatements
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithmeticCore.D
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex wittMap_rename_genericWitt rename_mem_weightedSubmodule indexWeight_mapDomain_reindex)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

abbrev productDepth (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def embedAtIndex (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : CoordPolynomial K depthTwo →ₐ[K] CoordPolynomial K (productDepth d) :=
  rename (mapCoordIndex (fun l : Fin 5 => (l, i)) (depPrime := depthTwo) (dep := productDepth d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem mem_weight_at_most_mono4 {x y : ℝ} {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω x) (h : x ≤ y) : Q ∈ weightAtMost p dep K ω y :=
  mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

theorem weight_at_most_mono13 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y := fun _ hQ => mem_weight_at_most_mono4 hQ h

theorem one_mem_weight_at_most_zero7 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

theorem weight_at_most_mul_le5 (x y : ℝ) : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

theorem mem_submodule_mul_mono2 {M M' N N' : Submodule K (CoordPolynomial K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : CoordPolynomial K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mul_mem_mul_weight_at_most_right2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightAtMost p dep K ω x * weightAtMost p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_submodule_mul_mono2 le_rfl (weight_at_most_mul_le5 x y) h1

theorem mul_mem_mul_weight_at_most_left2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ weightAtMost p dep K ω x) (hQ : Q ∈ M * weightAtMost p dep K ω y) : P * Q ∈ M * weightAtMost p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_weight_at_most_right2 M hQ hP

theorem mul_mem_prod_mul_weight_at_most2 (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) : P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightAtMost p dep K ω x * (B * weightAtMost p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_submodule_mul_mono2 le_rfl (weight_at_most_mul_le5 x y) h1

theorem mem_mul_weight_at_most_mono2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P : CoordPolynomial K dep} (hP : P ∈ M * weightAtMost p dep K ω x)
    (h : x ≤ y) : P ∈ M * weightAtMost p dep K ω y :=
  mem_submodule_mul_mono2 le_rfl (weight_at_most_mono13 h) hP

theorem prod_mem_weight_at_most6 {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero7
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mem_weight_at_most_scale {c γ : ℝ} (hc : 0 ≤ c) {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have h1 := mem_weightAtMost_iff.1 hQ a ha
  have e : indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem prod_weight_bound_and_mem_sup4 {α : Type} [DecidableEq α] (M : Submodule K (CoordPolynomial K dep)) (A : α → Submodule K (CoordPolynomial K dep))
    (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hSumLeTwice : e + a ≤ β) (hbLe : b ≤ β) (hcLe4 : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b) (hc : ∀ i, y i ∈ weightAtMost p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔ M * weightAtMost p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_at_most_zero7
    · have h1 : (1 : CoordPolynomial K dep) ∈ (1 : Submodule K (CoordPolynomial K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_weight_at_most_zero7 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_weight_at_most_mono4 (mul_mem_weightAtMost (hA j hx) (ihx hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hWitness => mul_mem_weightAtMost (ihx hu) hWitness) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_at_most_mono2 _ (mul_mem_prod_mul_weight_at_most2 _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_at_most_mono2 _ (mul_mem_mul_weight_at_most_right2 M hy2 hx1Weight)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hSumLeTwice hn])
    · exact mem_mul_weight_at_most_mono2 _ (mul_mem_mul_weight_at_most_left2 M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem ev_comp_eq_ev_comp_rename (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) :
    ev K depPrime (fun k => z (φ k)) = (ev K dep z).comp (rename (mapCoordIndex φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X, ev_X]
  rfl

theorem rename_mem_weight_at_least3 (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : CoordPolynomial K depPrime}
    (hQ : Q ∈ weightAtLeast p depPrime K (fun k => ω (φ k)) γ) : rename (mapCoordIndex φ h) Q ∈ weightAtLeast p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ indexWeight p ω _
  rw [indexWeight_mapDomain_reindex]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem map_eval_coeff {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    rho2 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (rho2 G m0 q) := by
  fin_cases q
  · simp only [rho2, embedCurvePolynomial, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [rho2]

theorem map_embed_comp_map_const (i : Fin d) :
    (WittVector.map (p := p) (embedAtIndex K i : CoordPolynomial K depthTwo →+* CoordPolynomial K (productDepth d))).comp
      (WittVector.map (p := p) (C : K →+* CoordPolynomial K depthTwo)) = WittVector.map (p := p) (C : K →+* CoordPolynomial K (productDepth d)) := by
  ext x j
  simp [WittVector.map_coeff, embedAtIndex]

variable {R : Type} [CommRing R]

def relationWittFamily2 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    CoordinateFamily p (Fin 2) (CoordPolynomial K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (wittVariables p depthTwo K) (rho2 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def productRelationFamily (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    CoordinateFamily p (Fin 2 × Fin d) (CoordPolynomial K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => wittVariables p (productDepth d) K (l, q.2)) (rho2 G m0 q.1)

theorem map_embed_relation_witt_family (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    CoordinateFamily.map (embedAtIndex K i : CoordPolynomial K depthTwo →+* CoordPolynomial K (productDepth d)) (relationWittFamily2 σ G m0 i) = fun j => productRelationFamily σ G m0 (j, i) := by
  funext j
  simp only [CoordinateFamily.map, relationWittFamily2, productRelationFamily]
  rw [map_eval_coeff, eval₂_comp_left, eval₂_map, map_embed_comp_map_const]
  congr 1
  funext l
  exact wittMap_rename_genericWitt (φ := fun l : Fin 5 => (l, i)) (depPrime := depthTwo) (dep := productDepth d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem ev_embed_at_index (w : CoordinateFamily p (Fin 5 × Fin d) K) (i : Fin d) (P : CoordPolynomial K depthTwo) :
    ev K (productDepth d) w (embedAtIndex K i P) = ev K depthTwo (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (ev_comp_eq_ev_comp_rename (depPrime := depthTwo) (dep := productDepth d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem embed_at_index_mem_weight_at_most (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : CoordPolynomial K depthTwo}
    (hQ : Q ∈ weightAtMost p depthTwo K (fun l => ω (l, i)) γ) : embedAtIndex K i Q ∈ weightAtMost p (productDepth d) K ω γ :=
  rename_mem_weightedSubmodule (φ := fun l : Fin 5 => (l, i)) (depPrime := depthTwo) (dep := productDepth d) (fun _ => rfl) hQ

theorem embed_at_index_frobenius_lift (i : Fin d) (l : Fin 5) :
    embedAtIndex K i (wittFrobeniusSubstitution p depthTwo K (X l)) = wittFrobeniusSubstitution p (productDepth d) K (X (l, i)) := by
  rw [wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← wittMap_rename_genericWitt (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (depPrime := depthTwo) (dep := productDepth d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem relation_space_map_embed_le (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (relationSpace p K 2 k (relationWittFamily2 σ G m0 i)).map (embedAtIndex K i).toLinearMap ≤ relationSpace p K 2 k' (productRelationFamily σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (mapCoordIndex (fun j : Fin 2 => (j, i)) (depPrime := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weight_at_least3 (ω := 1) _ _ hA'.1, rename_mem_weightedSubmodule (ω := 1) _ (mem_weight_at_most_mono4 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_eq, map_embed_relation_witt_family]
  exact (DFunLike.congr_fun (ev_comp_eq_ev_comp_rename (depPrime := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (productRelationFamily σ G m0)) A).symm

theorem embed_at_index_mem_ideal_weight (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k hCompat8 : ℕ) (hk : hCompat8 ≤ k) (i : Fin d) {P : CoordPolynomial K depthTwo}
    (hP : P ∈ (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ G m0 i)) *
      weightAtMost p depthTwo K 1 hCompat8) :
    embedAtIndex K i P ∈ Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} * weightAtMost p (productDepth d) K 1 hCompat8 ⊔
      relationSpace p K 2 k (productRelationFamily σ G m0) * weightAtMost p (productDepth d) K 1 hCompat8 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ G m0 i) ≤
      (Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} ⊔ relationSpace p K 2 k (productRelationFamily σ G m0)).comap
        (embedAtIndex K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, embed_at_index_frobenius_lift]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (relation_space_map_embed_le σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {wittFrobeniusSubstitution p depthTwo K (X 0) ^ (n + 1)} ⊔ relationSpace p K 2 hCompat8 (relationWittFamily2 σ G m0 i)) *
      weightAtMost p depthTwo K 1 hCompat8 ≤ ((Submodule.span K {wittFrobeniusSubstitution p (productDepth d) K (X (0, i)) ^ (n + 1)} ⊔
        relationSpace p K 2 k (productRelationFamily σ G m0)) * weightAtMost p (productDepth d) K 1 hCompat8).comap (embedAtIndex K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v hWitness => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (embed_at_index_mem_weight_at_most (ω := 1) i hWitness)
  exact h2 hP

end conj

theorem embedding_product_nonvanishing_holds : EmbeddingProductNonvanishingStatement := by
  intro a N d k p _ R _ σ G m0 z tau hτ hk hP
  classical
  choose P hP1 hP2 hPProp3 hPNeZero3 using hP
  have hThresholdSucc : degreeBound17 a N + 1 ≤ hCompat8 a N := by unfold hCompat8; omega
  have hdThreshLe : (d : ℝ) * hCompat8 a N ≤ k := by
    have : d * hCompat8 a N ≤ k := (Nat.mul_le_mul_right (hCompat8 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have hdTwoThreshLe : (d : ℝ) * (2 * hCompat8 a N) ≤ k := by
    have : d * (2 * hCompat8 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, embedAtIndex (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hProdMem : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 k := by
      refine mem_weight_at_most_mono4 (prod_mem_weight_at_most6 _ _ (fun _ => (hCompat8 a N : ℝ)) fun i _ => embed_at_index_mem_weight_at_most (ω := 1) i (hP1 i)) ?_
      simpa using hdThreshLe
    have hwt : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈
        weightAtMost p (productDepth d) (PrimeFieldClosure p) (fun q => tau * wt a q.1) (d * degreeBound17 a N * tau) := by
      refine mem_weight_at_most_mono4 (prod_mem_weight_at_most6 _ _ (fun _ => tau * (degreeBound17 a N : ℝ)) fun i _ =>
        embed_at_index_mem_weight_at_most (ω := fun q => tau * wt a q.1) i (mem_weight_at_most_scale hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hProdMemSpan : ∏ i, embedAtIndex (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i))) ^ (degreeBound17 a N + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 k (productRelationFamily σ G m0)) * weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i)) ^ (degreeBound17 a N + 1)} ≤
          weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 ((degreeBound17 a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : wittFrobeniusSubstitution p (productDepth d) (PrimeFieldClosure p) (X (0, i)) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
          SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using pow_mem_weight_le hx (degreeBound17 a N + 1)
      have hy := fun i : Fin d => embed_at_index_mem_ideal_weight σ G m0 (degreeBound17 a N) k (hCompat8 a N)
        ((Nat.le_mul_of_pos_left (hCompat8 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hPProp3 i)
      have hc : ∀ i : Fin d, embedAtIndex (PrimeFieldClosure p) i (P i) ∈ weightAtMost p (productDepth d) (PrimeFieldClosure p) 1 (hCompat8 a N : ℝ) :=
        fun i => embed_at_index_mem_weight_at_most (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ hCompat8 a N := Nat.cast_nonneg _
      have hSumLeTwice : ((degreeBound17 a N + 1 : ℕ) : ℝ) + hCompat8 a N ≤ 2 * hCompat8 a N := by
        have : ((degreeBound17 a N + 1 : ℕ) : ℝ) ≤ hCompat8 a N := by exact_mod_cast hThresholdSucc
        linarith
      have key := (prod_weight_bound_and_mem_sup4 _ _ _ hSumLeTwice (by linarith : (hCompat8 a N : ℝ) ≤ 2 * hCompat8 a N)
        (by linarith : (hCompat8 a N : ℝ) ≤ 2 * hCompat8 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (weight_at_most_mono13 hdThreshLe hWitness))
        (Submodule.mul_le.2 fun u hu v hWitness => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (weight_at_most_mono13 hdTwoThreshLe hWitness))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hProdMem, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => hProdMemSpan⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [ev_embed_at_index]; exact hPNeZero3 i

end ArithmeticCore.D
