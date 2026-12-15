/- Reading edition
Constructs bounded integer linear combinations of given field elements that are
algebraically independent over the parameter field, with every element integral over them,
proved by induction on the number of elements.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta
open scoped Polynomial

private theorem nat_degree_and_coeff_prod_pow_linear {R : Type*} [CommRing R] {ι : Type*} (L : ι → R[X]) (b : ι → R)
    (hL : ∀ i, (L i).natDegree ≤ 1) (hb : ∀ i, (L i).coeff 1 = b i) (s : Finset ι) (m : ι → ℕ) :
    (∏ i ∈ s, L i ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
      (∏ i ∈ s, L i ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, b i ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (L j ^ m j).natDegree ≤ m j :=
      (Polynomial.natDegree_pow_le_of_le _ (hL j)).trans (by simp)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    have hc := Polynomial.coeff_pow_of_natDegree_le (m := m j) (hL j)
    rw [mul_one] at hc
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, hc, hb, ih.2]

private theorem nat_degree_and_coeff_aeval_affine {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    (Q : MvPolynomial ι R) (w : ι → S) (a : ι → R) {d : ℕ} (hd : Q.totalDegree ≤ d) :
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).natDegree ≤ d ∧
    (aeval (fun i => Polynomial.C (algebraMap R S (a i)) * Polynomial.X +
      Polynomial.C (w i)) Q).coeff d =
        algebraMap R S (eval a (homogeneousComponent d Q)) := by
  classical
  set L : ι → S[X] := fun i =>
    Polynomial.C (algebraMap R S (a i)) * Polynomial.X + Polynomial.C (w i)
  have key := fun e : ι →₀ ℕ => nat_degree_and_coeff_prod_pow_linear L (fun i => algebraMap R S (a i))
    (fun i => Polynomial.natDegree_linear_le) (fun i => by simp [L]) e.support e
  have hDegree27 : ∀ e ∈ Q.support, ∑ i ∈ e.support, e i ≤ d := fun e he => (le_totalDegree he).trans hd
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (by simpa using (key e).1.trans (hDegree27 e he))
  rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [Finsupp.degree_apply] at h
    subst h
    rw [(key e).2, MvPolynomial.eval_monomial, map_mul, Finsupp.prod, map_prod]
    simp
  · have hlt : ∑ i ∈ e.support, e i < d :=
      lt_of_le_of_ne (hDegree27 e he) (by rwa [Finsupp.degree_apply] at h)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key e).1.trans_lt hlt), mul_zero]


private theorem homogeneous_component_total_degree_ne_zero2 {R ι : Type*} [CommRing R]
    {Q : MvPolynomial ι R} (hQ : Q ≠ 0) : homogeneousComponent Q.totalDegree Q ≠ 0 := by
  obtain ⟨e, he, hed⟩ := Finset.exists_mem_eq_sup Q.support (support_nonempty.mpr hQ)
    fun s => s.sum fun _ k => k
  intro h0
  have hDegree27 : e.degree = Q.totalDegree := by rw [Finsupp.degree_apply]; exact hed.symm
  have hc := congrArg (fun p : MvPolynomial ι R => p.coeff e) h0
  simp only [coeff_homogeneousComponent, hDegree27, ite_true] at hc
  exact mem_support_iff.mp he (by simpa using hc)

private theorem exists_bounded_nat_top_component_ne_zero {F ι : Type*} [Field F] [CharZero F] [Finite ι]
    {Q : MvPolynomial ι F} (hQ : Q ≠ 0) : ∃ a : ι → ℕ, (∀ i, a i ≤ Q.totalDegree) ∧
      eval (fun i => (a i + 1 : F)) (homogeneousComponent Q.totalDegree Q) ≠ 0 := by
  classical
  by_contra! h
  set d := Q.totalDegree
  let S : ι → Finset F := fun _ => (Finset.range (d + 1)).image fun m : ℕ => (m + 1 : F)
  have hS : ∀ i, (S i).card = d + 1 := fun i => by
    rw [Finset.card_image_of_injective _ fun m n hmn => by simpa using hmn, Finset.card_range]
  refine homogeneous_component_total_degree_ne_zero2 hQ
    (eq_zero_of_eval_zero_at_prod_finset _ S (fun i => ?_) fun x hx => ?_)
  · rw [hS i, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree (homogeneousComponent d Q) i).trans
      (homogeneousComponent_isHomogeneous d Q).totalDegree_le
  · choose m hm hmEq5 using fun i => Finset.mem_image.mp (hx i)
    have := h m fun i => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm i))
    rwa [show x = fun i => (m i + 1 : F) from funext fun i => (hmEq5 i).symm]

private theorem aeval_pderiv_inr3 {R γ ι : Type*} [CommRing R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) (i : ι) :
    aeval (Sum.elim (fun j => C (cc j)) X) (pderiv (Sum.inr i) P) =
      pderiv i (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with j | j
    · simp [hp]
    · simp only [map_mul, Derivation.leibniz, pderiv_X]
      simp [Pi.single_apply, apply_ite, hp]

private theorem total_degree_aeval_sum_elim_le {R γ ι : Type*} [CommRing R] [Nontrivial R] (cc : γ → R)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P).totalDegree ≤
      P.totalDegree := by
  classical
  have h1 : ∀ v, (Sum.elim (fun j => C (cc j)) X v : MvPolynomial ι R).totalDegree ≤ 1 := by
    rintro (j | j)
    · simp
    · exact (totalDegree_X j).le
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun e he => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree he))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (e v) (h1 v))


private theorem is_integral_of_mem_subalgebra5 {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : Subalgebra F K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

private theorem is_integral_of_affine_line_root {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    (A : Subalgebra F K) (Q : MvPolynomial ι F) (w : ι → A) (a : ι → F) (t : K)
    (ha : eval a (homogeneousComponent Q.totalDegree Q) ≠ 0)
    (ht : aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q = 0) : IsIntegral A t := by
  set u := eval a (homogeneousComponent Q.totalDegree Q)
  set R : Polynomial A := aeval (fun i => Polynomial.C (algebraMap F A (a i)) * Polynomial.X +
    Polynomial.C (w i)) Q with hRDef
  obtain ⟨hDegree27, hcoeff⟩ := nat_degree_and_coeff_aeval_affine Q w a le_rfl
  rw [← hRDef] at hDegree27 hcoeff
  have hR : R.natDegree = Q.totalDegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hDegree27
    (by rw [hcoeff]; exact (map_ne_zero_iff _ (algebraMap F A).injective).mpr ha)
  refine ⟨Polynomial.C (algebraMap F A u⁻¹) * R,
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_, ?_⟩
  · rw [Polynomial.leadingCoeff, hR, hcoeff, ← map_mul, inv_mul_cancel₀ ha, map_one]
  · have hRealization : Polynomial.aeval t R = aeval (fun i => (w i : K) + algebraMap F K (a i) * t) Q := by
      rw [hRDef, ← AlgHom.restrictScalars_apply F, ← AlgHom.comp_apply, comp_aeval]
      refine congrArg (fun f : ι → K => aeval f Q) (funext fun i => ?_)
      simp only [AlgHom.restrictScalars_apply, map_add, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply]
      rw [add_comm]
      rfl
    rw [← Polynomial.aeval_def, map_mul, hRealization, ht, mul_zero]

private theorem is_integral_of_adjoin_integral2 {F K : Type*} [Field F] [Field K] [Algebra F K]
    (B : Subalgebra F K) {s : Set K} (hs : ∀ y ∈ s, IsIntegral B y) {x : K}
    (hx : IsIntegral (Algebra.adjoin F s) x) : IsIntegral B x := by
  let C := integralClosure B K
  have hle : Algebra.adjoin F s ≤ C.restrictScalars F := Algebra.adjoin_le fun y hy => hs y hy
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : Algebra.adjoin F s →+* C := (Subalgebra.inclusion hle).toRingHom
  have hCx : IsIntegral C x := ⟨p.map ψ, hp.map ψ, by rw [Polynomial.eval₂_map]; exact hpx⟩
  exact isIntegral_trans (R := B) (A := C) x hCx


private theorem aeval_aeval_sum_elim3 {R K γ ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (cc : γ → R) (z : ι → K) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval z (aeval (Sum.elim (fun j => C (cc j)) X : γ ⊕ ι → MvPolynomial ι R) P) =
      aeval (Sum.elim (fun j => algebraMap R K (cc j)) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => rcases v with j | j <;> simp [hp]

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hWitness⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hWitness⟩

private theorem alg_of_size_nat_mul_sub_nat_mul {G : ℕ → ℕ} (hG : Good G) (hSizeBounds4 : Size2.ArithmeticSizeBounds G)
    (E : IndependentParameterField) {h m n : ℕ} {u v : E.K} (hu : AlgOfSize2 h E.y u) (hWitness : AlgOfSize2 h E.y v)
    (hm : m ≤ 2 ^ G h) (hn : n ≤ 2 ^ G h) : AlgOfSize2 (G^[5] h) E.y (m * u - n * v) := by
  have hu1 := alg_of_size_mono2 (hG.lowerTail h).le hu
  have hv1 := alg_of_size_mono2 (hG.lowerTail h).le hWitness
  have hint : ∀ k : ℕ, k ≤ 2 ^ G h → AlgOfSize2 (G (G h)) E.y (k : E.K) := fun k hk => by
    simpa using (hSizeBounds4 E (G h) u u hu1 hu1).2.2.2.2.2 k (by simpa using hk)
  have hmAux := (hSizeBounds4 E _ _ _ (hint m hm) (alg_of_size_mono2 (hG.lowerTail _).le hu1)).2.1
  have hNormV := (hSizeBounds4 E _ _ _ (hint n hn) (alg_of_size_mono2 (hG.lowerTail _).le hv1)).2.1
  rw [sub_eq_add_neg]
  exact (hSizeBounds4 E _ _ _ (alg_of_size_mono2 (hG.lowerTail _).le hmAux) (hSizeBounds4 E _ _ _ hNormV hNormV).2.2.1).1



private def BoundedNoetherFrame (E : IndependentParameterField) {γ ι : Type} [Fintype ι] (c : γ → E.K) (z : ι → E.K)
    (e : ℕ) : Prop :=
  ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), r ≤ Fintype.card ι ∧ (∀ k i, (ℓ k i).natAbs ≤ e) ∧
    (∀ k, AlgOfSize2 e E.y (∑ i, (ℓ k i : E.K) * z i)) ∧
    AlgebraicIndependent (gen c) (fun k => ∑ i, (ℓ k i : E.K) * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (ℓ k i : E.K) * z i)) (z i)

private theorem noether_frame_of_independent (E : IndependentParameterField) {γ ι : Type} [Fintype ι]
    (c : γ → E.K) (z : ι → E.K) {h e : ℕ} (hLe40 : h ≤ e) (he : ι → 1 ≤ e)
    (hz : ∀ i, AlgOfSize2 h E.y (z i)) (hind : AlgebraicIndependent (gen c) z) :
    BoundedNoetherFrame E c z e := by
  classical
  let σ := (Fintype.equivFin ι).symm
  have hf : ∀ k, ∑ i, (((if σ k = i then 1 else 0 : ℤ)) : E.K) * z i = z (σ k) := fun k => by
    simp
  refine ⟨Fintype.card ι, fun k i => if σ k = i then 1 else 0, le_rfl, fun k i => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simpa using he i
    · simp
  · simp only [hf]
    exact ⟨fun k => alg_of_size_mono2 hLe40 (hz (σ k)), hind.comp σ σ.injective,
      fun i => is_integral_of_mem_subalgebra5 (Algebra.subset_adjoin ⟨σ.symm i, by simp⟩)⟩

private theorem noether_frame_of_card_le {G : ℕ → ℕ} (hG : Good G) (hSizeBounds4 : Size2.ArithmeticSizeBounds G)
    (hPolyExists3 : Size2.RelativeSimpleRelationBound G) (E : IndependentParameterField) {γ : Type} [Fintype γ] (c : γ → E.K) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] (z : ι → E.K) (h : ℕ), Fintype.card ι ≤ n → E.StructuralData h c →
      E.StructuralData h z → BoundedNoetherFrame E c z (G^[7 * n] h) := by
  induction n with
  | zero =>
    intro ι _ z h hn _ hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp hn)
    exact noether_frame_of_independent E c z (hG.le_growth_iterate _ h) isEmptyElim hz.2.2
      algebraicIndependent_empty_type
  | succ n ih =>
    intro ι _ z h hn hc hz
    rw [show 7 * (n + 1) = 7 * n + 5 + 1 + 1 by ring]
    by_cases hind : AlgebraicIndependent (gen c) z
    · exact noether_frame_of_independent E c z (hG.le_growth_iterate _ h)
        (fun _ => le_trans (by omega) (hG.add_le_iterate _ h)) hz.2.2 hind
    classical
    obtain ⟨P, hPb, hP0, i0, hNatDegEq⟩ := hPolyExists3 E h γ ι c z hc hz hind
    let cc : γ → gen c := fun j => ⟨c j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    let Q : MvPolynomial ι (gen c) := aeval (Sum.elim (fun j => C (cc j)) X) P
    have hQz : ∀ R : MvPolynomial (γ ⊕ ι) ℤ,
        aeval z (aeval (Sum.elim (fun j => C (cc j)) X) R : MvPolynomial ι (gen c)) =
          aeval (Sum.elim c z) R := fun R => aeval_aeval_sum_elim3 cc z R
    have hQ : Q ≠ 0 := fun h0 => hNatDegEq (by
      rw [← hQz, aeval_pderiv_inr3]
      simp [Q, h0])
    obtain ⟨a, hDep2, ha⟩ := exists_bounded_nat_top_component_ne_zero hQ
    have hDegree27 : Q.totalDegree ≤ G h := (total_degree_aeval_sum_elim_le cc P).trans hPb.1
    have hb : ∀ i, a i + 1 ≤ 2 ^ G h := fun i =>
      (Nat.succ_le_succ ((hDep2 i).trans hDegree27)).trans Nat.lt_two_pow_self
    have hNonneg6 : ((a i0 + 1 : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    let z' : {i // i ≠ i0} → E.K := fun i =>
      ((a i0 + 1 : ℕ) : E.K) * z i - ((a i + 1 : ℕ) : E.K) * z i0
    let A := Algebra.adjoin (gen c) (Set.range z')
    let t := z i0 / ((a i0 + 1 : ℕ) : E.K)
    have hinv : ((a i0 + 1 : ℕ) : E.K)⁻¹ ∈ A := by
      simpa using A.algebraMap_mem ((a i0 + 1 : ℕ) : gen c)⁻¹
    let w : ι → A := fun i => if hi : i = i0 then 0 else
      ⟨((a i0 + 1 : ℕ) : E.K)⁻¹ * z' ⟨i, hi⟩, A.mul_mem hinv (Algebra.subset_adjoin ⟨_, rfl⟩)⟩
    have hw : ∀ i, (w i : E.K) + algebraMap (gen c) E.K ((a i + 1 : ℕ) : gen c) * t = z i := by
      intro i
      by_cases hi : i = i0
      · subst hi
        simp [w, t]
        field_simp
      · simp [w, hi, z', t]
        field_simp
        ring
    have ht : IsIntegral A t :=
      is_integral_of_affine_line_root A Q w (fun i => ((a i + 1 : ℕ) : gen c)) t
        (by simpa using ha) (by simp_rw [hw]; rw [hQz]; exact hP0)
    have hAnalyticAux : ∀ i, IsIntegral A (z i) := fun i => by
      rw [← hw i]
      exact (is_integral_of_mem_subalgebra5 (w i).2).add ((is_integral_of_mem_subalgebra5 (A.algebraMap_mem _)).mul ht)
    have hcard : Fintype.card {i // i ≠ i0} ≤ n :=
      Nat.lt_succ_iff.mp
        ((Fintype.card_subtype_lt (p := fun i => i ≠ i0) (x := i0) (by simp)).trans_le hn)
    have hmono := hG.le_growth_iterate 5 h
    obtain ⟨r, scaledForm, hr, hEllSpec, hsize, hFormBound4, hint⟩ := ih _ z' (G^[5] h) hcard
      ⟨hc.1.trans hmono, hc.2.1.trans hmono, fun l => alg_of_size_mono2 hmono (hc.2.2 l)⟩
      ⟨hz.1.trans hmono, (Fintype.card_subtype_le _).trans (hz.2.1.trans hmono),
        fun i => alg_of_size_nat_mul_sub_nat_mul hG hSizeBounds4 E (hz.2.2 i) (hz.2.2 i0) (hb i0) (hb i)⟩
    have heBound2 : G^[7 * n] (G^[5] h) = G^[7 * n + 5] h :=
      (Function.iterate_add_apply G (7 * n) 5 h).symm
    have hPowBound8 : 2 ^ G h ≤ G^[7 * n + 5] h :=
      hG.up (hG.two_pow_le_growth (i := 1) (b := h) le_rfl) (by omega)
    have hmul : ∀ x : ℕ, x ≤ G^[7 * n] (G^[5] h) → x * 2 ^ G h ≤ G^[7 * n + 5 + 1] h :=
      fun x hx => hG.val_prod_le_add (hx.trans heBound2.le) hPowBound8
    have hCardOther : Fintype.card {i // i ≠ i0} ≤ G^[7 * n + 5 + 1] h :=
      ((Fintype.card_subtype_le _).trans hz.2.1).trans (hG.le_growth_iterate _ h)
    let ℓ : Fin r → ι → ℤ := fun k i => if hi : i = i0 then
        -∑ j : {i // i ≠ i0}, scaledForm k j * ((a j + 1 : ℕ) : ℤ)
      else scaledForm k ⟨i, hi⟩ * ((a i0 + 1 : ℕ) : ℤ)
    have h0 : ∀ k, ℓ k i0 = -∑ j : {i // i ≠ i0}, scaledForm k j * ((a j + 1 : ℕ) : ℤ) :=
      fun k => by simp [ℓ]
    have h1 : ∀ k (j : {i // i ≠ i0}), ℓ k j = scaledForm k j * ((a i0 + 1 : ℕ) : ℤ) :=
      fun k j => by simp [ℓ, j.2]
    have hf : ∀ k, ∑ i, (ℓ k i : E.K) * z i = ∑ j, (scaledForm k j : E.K) * z' j := by
      intro k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i0, h0, Int.cast_neg, Int.cast_sum, neg_mul,
        Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1]
      simp only [z']
      push_cast
      ring
    have hFrameCond : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ j, (scaledForm k j : E.K) * z' j :=
      funext hf
    have hℓ : ∀ k i, (ℓ k i).natAbs ≤ G^[7 * n + 5 + 1 + 1] h := by
      intro k i
      by_cases hiEq4 : i = i0
      · subst hiEq4
        rw [h0, Int.natAbs_neg]
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ j, (scaledForm k j * ((a j + 1 : ℕ) : ℤ)).natAbs
            ≤ ∑ _j : {j // j ≠ i}, G^[7 * n] (G^[5] h) * 2 ^ G h :=
              Finset.sum_le_sum fun j _ => by
                rw [Int.natAbs_mul, Int.natAbs_natCast]
                exact Nat.mul_le_mul (hEllSpec k j) (hb j)
          _ = Fintype.card {j // j ≠ i} * (G^[7 * n] (G^[5] h) * 2 ^ G h) := by simp
          _ ≤ G^[7 * n + 5 + 1 + 1] h := hG.val_prod_le_add hCardOther (hmul _ le_rfl)
      · rw [show ℓ k i = scaledForm k ⟨i, hiEq4⟩ * ((a i0 + 1 : ℕ) : ℤ) by simp [ℓ, hiEq4],
          Int.natAbs_mul, Int.natAbs_natCast]
        exact hG.up ((Nat.mul_le_mul_left _ (hb i0)).trans (hmul _ (hEllSpec k _))) (by omega)
    have hle : G^[7 * n] (G^[5] h) ≤ G^[7 * n + 5 + 1 + 1] h :=
      heBound2.le.trans (hG.iterate_growth_le_tower (by omega) le_rfl)
    refine ⟨r, ℓ, hr.trans (Fintype.card_subtype_le _), hℓ, fun k => ?_, ?_, fun i => ?_⟩
    · rw [hf k]
      exact alg_of_size_mono2 hle (hsize k)
    · rw [hFrameCond]
      exact hFormBound4
    · rw [hFrameCond]
      exact is_integral_of_adjoin_integral2 _ (by rintro _ ⟨j, rfl⟩; exact hint j) (hAnalyticAux i)

theorem relative_normalization_of_size_estimates : RelativeNormalizationOfSizeEstimates := by
  intro G G' hIndexJ hSizeBounds4 hPolyExists3 E g γ ι _ _ c z hc hz
  have hG := hIndexJ.1
  obtain ⟨r, ℓ, hr, hℓ, hsize, hind, hint⟩ :=
    noether_frame_of_card_le hG hSizeBounds4 hPolyExists3 E c (Fintype.card ι) ι z g le_rfl hc hz
  have h7 : 7 * Fintype.card ι ≤ G^[99] g :=
    calc 7 * Fintype.card ι ≤ 7 * g := Nat.mul_le_mul_left 7 hz.2.1
      _ ≤ (g + 2) ^ 2 := by
        have : (0 : ℤ) ≤ ((g : ℤ) - 2) ^ 2 := sq_nonneg _
        zify
        nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := hG.2 g
      _ ≤ G^[99] g := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  have hbound : G^[7 * Fintype.card ι] g ≤ G' g :=
    (hG.iterate_growth_le_tower h7 le_rfl).trans (by simpa [jump2] using hIndexJ.2 g)
  have hg : g ≤ G' g := (hG.le_growth_iterate _ g).trans hbound
  refine ⟨r, ℓ, fun k i => (hℓ k i).trans hbound,
    ⟨hc.1.trans hg, ?_, fun k => alg_of_size_mono2 hbound (hsize k)⟩, hind, hint⟩
  rw [Fintype.card_fin]
  exact hr.trans (hz.2.1.trans hg)

end ArithmeticCore.Specialization12
