/- Reading edition
Combines individual Witt witnesses across coefficient embeddings by renaming coordinates
and controlling product weights, relation spaces and nonvanishing under evaluation.
-/

import P.ExplicitBounds.E.ExplicitCurveReductionStatements
import P.CoordinateModels.R.ReindexingAndWeightFiltrations

noncomputable section
namespace ArithBounds.Curves2
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding (mapCoordIndex wittMap_rename_genericWitt
    rename_mem_weightedSubmodule indexWeight_mapDomain_reindex)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private abbrev productWittDepth (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def embedWittBlock (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    CoordPolynomial K fiveVariableWittDepth →ₐ[K] CoordPolynomial K (productWittDepth d) :=
  rename (mapCoordIndex (fun l : Fin 5 => (l, i)) (depPrime := fiveVariableWittDepth) (dep := productWittDepth d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem weight_at_most_mono8 {x y : ℝ} (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem one_mem_weight_at_most_zero6 : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0

private theorem weight_at_most_mul_le3 (x y : ℝ) :
    weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

private theorem mul_mem_mul_mul_weight_at_most (A B : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) :
    P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (weight_at_most_mul_le3 x y) h

private theorem mul_mem_mul_weight_at_most (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P Q : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (weight_at_most_mul_le3 x y) h

private theorem mem_mul_weight_at_most_of_le2 (M : Submodule K (CoordPolynomial K dep)) {x y : ℝ} {P : CoordPolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (h : x ≤ y) : P ∈ M * weightAtMost p dep K ω y :=
  mul_le_mul' le_rfl (weight_at_most_mono8 h) hP

private theorem prod_mem_weight_at_most2 {α : Type} (S : Finset α) (f : α → CoordPolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero6
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem mem_weight_at_most_scale2 {c γ : ℝ} (hc : 0 ≤ c) {Q : CoordPolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω γ) : Q ∈ weightAtMost p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have e : indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hc

private theorem prod_weight_bound_and_mem_sup2 {α : Type} (M : Submodule K (CoordPolynomial K dep))
    (A : α → Submodule K (CoordPolynomial K dep)) (y : α → CoordPolynomial K dep) {a b c e β : ℝ} (hSumLe21 : e + a ≤ β)
    (hBLeBeta : b ≤ β) (hCLeBeta : c ≤ β) (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b)
    (hc : ∀ i, y i ∈ weightAtMost p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔
      M * weightAtMost p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weight_at_most_zero6
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (one_mem_weight_at_most_zero6 (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨ihx, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      weight_at_most_mono8 (by push_cast; linarith) (mul_mem_weightAtMost (hA j hx) (ihx hz)), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hySum⟩ := Submodule.mem_sup.1 (hy j)
    have hx1Weight : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hWitness => mul_mem_weightAtMost (ihx hu) hWitness) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + x2 * y j := by rw [← hySum]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact mem_mul_weight_at_most_of_le2 _ (mul_mem_mul_mul_weight_at_most _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_weight_at_most_of_le2 _ (mul_mem_mul_weight_at_most M hy2 hx1Weight)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hSumLe21 hn])
    · exact mem_mul_weight_at_most_of_le2 _ (mul_mem_mul_weight_at_most M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem ev_comp_rename (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) (z : CoordinateFamily p ι S) :
    ev K depPrime (fun k => z (φ k)) = (ev K dep z).comp (rename (mapCoordIndex φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, ev_X, ev_X]
  rfl

private theorem rename_mem_weight_at_least2 (φ : κ → ι) (h : ∀ k, depPrime k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : CoordPolynomial K depPrime} (hQ : Q ∈ weightAtLeast p depPrime K (fun k => ω (φ k)) γ) :
    rename (mapCoordIndex φ h) Q ∈ weightAtLeast p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ indexWeight p ω _
  rw [indexWeight_mapDomain_reindex]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem curve_relations_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    curveRelations (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (curveRelations G m0 q) := by
  fin_cases q
  · simp only [curveRelations, fiveVariableEmbedding, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [curveRelations]

private theorem witt_map_embed_block_comp_constant (i : Fin d) :
    (WittVector.map (p := p) (embedWittBlock K i : CoordPolynomial K fiveVariableWittDepth →+* CoordPolynomial K
        (productWittDepth d))).comp
      (WittVector.map (p := p) (C : K →+* CoordPolynomial K fiveVariableWittDepth)) =
      WittVector.map (p := p) (C : K →+* CoordPolynomial K (productWittDepth d)) := by
  ext x j
  simp [WittVector.map_coeff, embedWittBlock]

variable {R : Type} [CommRing R]

private def singleWittRelations (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    CoordinateFamily p (Fin 2) (CoordPolynomial K fiveVariableWittDepth) :=
  fun q => eval₂ (WittVector.map C) (wittVariables p fiveVariableWittDepth K)
    (curveRelations (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def productWittRelations (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    CoordinateFamily p (Fin 2 × Fin d) (CoordPolynomial K (productWittDepth d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => wittVariables p (productWittDepth d) K (l, q.2))
    (curveRelations G m0 q.1)

private theorem map_single_witt_relations (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    CoordinateFamily.map (embedWittBlock K i : CoordPolynomial K fiveVariableWittDepth →+* CoordPolynomial K (productWittDepth d))
      (singleWittRelations σ G m0 i) = fun j => productWittRelations σ G m0 (j, i) := by
  funext j
  simp only [CoordinateFamily.map, singleWittRelations, productWittRelations]
  rw [curve_relations_map, eval₂_comp_left, eval₂_map, witt_map_embed_block_comp_constant]
  congr 1
  funext l
  exact wittMap_rename_genericWitt (φ := fun l : Fin 5 => (l, i)) (depPrime := fiveVariableWittDepth)
    (dep := productWittDepth d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem eval_embed_witt_block (w : CoordinateFamily p (Fin 5 × Fin d) K) (i : Fin d) (P :
    CoordPolynomial K fiveVariableWittDepth) :
    ev K (productWittDepth d) w (embedWittBlock K i P) = ev K fiveVariableWittDepth (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (ev_comp_rename (depPrime := fiveVariableWittDepth) (dep := productWittDepth d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem embed_witt_block_weight_bound (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : CoordPolynomial K fiveVariableWittDepth} (hQ : Q ∈ weightAtMost p fiveVariableWittDepth K (fun l => ω (l, i)) γ) :
    embedWittBlock K i Q ∈ weightAtMost p (productWittDepth d) K ω γ :=
  rename_mem_weightedSubmodule (φ := fun l : Fin 5 => (l, i)) (depPrime := fiveVariableWittDepth) (dep := productWittDepth d)
    (fun _ => rfl) hQ

private theorem embed_witt_block_frobenius_X (i : Fin d) (l : Fin 5) :
    embedWittBlock K i (wittFrobeniusSubstitution p fiveVariableWittDepth K (X l)) =
        wittFrobeniusSubstitution p (productWittDepth d) K (X (l, i)) := by
  rw [wittFrobeniusSubstitution, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← wittMap_rename_genericWitt (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (depPrime := fiveVariableWittDepth)
    (dep := productWittDepth d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem map_relation_space_le_product (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (ArithmeticCore.relationSpace p K 2 k (singleWittRelations σ G m0 i)).map (embedWittBlock K i).toLinearMap ≤
      ArithmeticCore.relationSpace p K 2 k' (productWittRelations σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (mapCoordIndex (fun j : Fin 2 => (j, i)) (depPrime := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨rename_mem_weight_at_least2 (ω := 1) _ _ hA'.1,
        rename_mem_weightedSubmodule (ω := 1) _ (weight_at_most_mono8 (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [ev_map_eq, map_single_witt_relations]
  exact (DFunLike.congr_fun (ev_comp_rename (depPrime := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (productWittRelations σ G m0)) A).symm

private theorem embed_witt_block_mem_sup (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k base9 : ℕ) (hk : base9 ≤ k) (i : Fin d)
    {P : CoordPolynomial K fiveVariableWittDepth}
    (hP : P ∈ (Submodule.span K {wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1)} ⊔
      ArithmeticCore.relationSpace p K 2 base9 (singleWittRelations σ G m0 i)) * weightAtMost p fiveVariableWittDepth K 1 base9) :
    embedWittBlock K i P ∈
      Submodule.span K {wittFrobeniusSubstitution p (productWittDepth d) K (X (0, i)) ^ (n + 1)} *
          weightAtMost p (productWittDepth d) K 1 base9 ⊔
        ArithmeticCore.relationSpace p K 2 k (productWittRelations σ G m0) * weightAtMost p (productWittDepth d) K 1 base9 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {wittFrobeniusSubstitution p fiveVariableWittDepth K (X 0) ^ (n + 1)} ⊔
      ArithmeticCore.relationSpace p K 2 base9 (singleWittRelations σ G m0 i) ≤
      (Submodule.span K {wittFrobeniusSubstitution p (productWittDepth d) K (X (0, i)) ^ (n + 1)} ⊔
        ArithmeticCore.relationSpace p K 2 k (productWittRelations σ G m0)).comap (embedWittBlock K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, embed_witt_block_frobenius_X]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (map_relation_space_le_product σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (embedWittBlock K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v hWitness =>
      Submodule.mem_comap.2 (embed_witt_block_weight_bound (ω := 1) i hWitness)) h2

end conj

theorem combine_witt_witnesses : ProductWittWitnessStatement := by
  intro a N d k p _ R _ σ G m0 z tau hτ hk hP
  classical
  choose P hP1 hP2 hDeg11 hNeZero20 using hP
  set base9 := relationWeightCutoff a N
  set n := witnessWeightBound a N
  have hSuccLeCompat : n + 1 ≤ base9 := by simp only [base9, n, relationWeightCutoff]; omega
  have hdk : (d : ℝ) * base9 ≤ k :=
    mod_cast (Nat.mul_le_mul_right base9 (by omega : d ≤ 2 * d)).trans hk
  have hDKLe : (d : ℝ) * (2 * base9) ≤ k := by
    exact_mod_cast (show d * (2 * base9) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, embedWittBlock (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hProdWeight : ∏ i, embedWittBlock (PrimeFieldClosure p) i (P i) ∈ weightAtMost p (productWittDepth d)
      (PrimeFieldClosure p) 1 k :=
      weight_at_most_mono8 (by simpa using hdk) (prod_mem_weight_at_most2 _ _ (fun _ => (base9 : ℝ))
        fun i _ => embed_witt_block_weight_bound (ω := 1) i (hP1 i))
    have hwt : ∏ i, embedWittBlock (PrimeFieldClosure p) i (P i) ∈
        weightAtMost p (productWittDepth d) (PrimeFieldClosure p) (fun q => tau * fiveVariableWeights a q.1) (d * n * tau) := by
      refine weight_at_most_mono8 (le_of_eq ?_) (prod_mem_weight_at_most2 _ _ (fun _ => tau * (n : ℝ)) fun i _ =>
        embed_witt_block_weight_bound (ω := fun q => tau * fiveVariableWeights a q.1) i
          (mem_weight_at_most_scale2 hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p (productWittDepth d) (PrimeFieldClosure p)
            (X (0, i)) ^ (n + 1)} ≤
          weightAtMost p (productWittDepth d) (PrimeFieldClosure p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : wittFrobeniusSubstitution p (productWittDepth d) (PrimeFieldClosure p) (X (0, i)) ∈
          weightAtMost p (productWittDepth d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
        SevenSlotEmbedding.exactWeight_implies_upper_bound (homogeneous_lift_exactWeight (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using pow_mem_weight_le hx (n + 1)
    have hy := fun i : Fin d => embed_witt_block_mem_sup σ G m0 n k base9
      ((Nat.le_mul_of_pos_left base9 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hDeg11 i)
    have hβ : ((n + 1 : ℕ) : ℝ) + base9 ≤ 2 * base9 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ base9 := by exact_mod_cast hSuccLeCompat
      linarith
    have key := (prod_weight_bound_and_mem_sup2 _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => embed_witt_block_weight_bound (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have hProdMemSpan : ∏ i, embedWittBlock (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, wittFrobeniusSubstitution p (productWittDepth d)
            (PrimeFieldClosure p) (X (0, i))) ^
          (n + 1)} ⊔ ArithmeticCore.relationSpace p (PrimeFieldClosure p) 2 k (productWittRelations σ G m0)) *
          weightAtMost p (productWittDepth d) (PrimeFieldClosure p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (weight_at_most_mono8 hdk), mul_le_mul' le_sup_right (weight_at_most_mono8 hDKLe)]
    simp only [ArithmeticCore.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hProdWeight, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      hProdMemSpan⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [eval_embed_witt_block]; exact hNeZero20 i

end ArithBounds.Curves2
