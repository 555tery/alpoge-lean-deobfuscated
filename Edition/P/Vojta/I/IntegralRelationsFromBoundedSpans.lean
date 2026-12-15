/- Reading edition
Combines normalization and span estimates to construct a monic relation for an integral
element with bounded degree and bounded polynomial coefficients.
-/

module

public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private lemma succ_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 1 ≤ G b := by
  have h1 : b + 1 ≤ (b + 2) ^ (b + 2) :=
    calc b + 1 ≤ b + 2 := by omega
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact h1.trans (hG.2 b)

private lemma bounded_mono86 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, bounded_mono86 h hb, he⟩

private lemma graded_family_mono4 {E : IndependentParameterField} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g')
    (hw : E.StructuralData g w) : E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_of_size_mono2 h (hw.2.2 l)⟩

private lemma exponent_le_sum2 {ι : Type} (s : ι →₀ ℕ) (i : ι) : s i ≤ s.sum fun _ e => e := by
  classical
  by_cases h : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact Nat.zero_le _

private lemma bounded_monomial_of_nat_abs_le_one2 {σ : Type} (s : σ →₀ ℕ) (e : ℤ) (g : ℕ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : Bounded2 g (monomial s e) := by
  classical
  refine ⟨(totalDegree_monomial_le s e).trans hs, ?_⟩
  calc ∑ a ∈ (monomial s e).support, ((monomial s e).coeff a).natAbs
      ≤ ∑ a ∈ ({s} : Finset (σ →₀ ℕ)), ((monomial s e).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = e.natAbs := by simp
    _ ≤ 2 ^ g := he.trans Nat.one_le_two_pow

private lemma alg_of_size_aeval_monomial {G : ℕ → ℕ} (hR : QuotientClosure G) (E : IndependentParameterField)
    {g : ℕ} {κ : Type} (w : κ → E.K)
    (hw : ∀ l, AlgOfSize2 g E.y (w l)) (s : κ →₀ ℕ) (e : ℤ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : AlgOfSize2 (G g) E.y (aeval w (monomial s e)) := by
  refine (hR E g κ).1 w _ hw ⟨monomial s e, 1, bounded_monomial_of_nat_abs_le_one2 s e g hs he, ?_, by simp, by simp⟩
  simpa using bounded_monomial_of_nat_abs_le_one2 (0 : κ →₀ ℕ) 1 g (by simp) (by simp)

private lemma total_degree_bind_linear_le {σ τ R : Type} [CommRing R] (F : σ → MvPolynomial τ R)
    (hF : ∀ i, (F i).totalDegree ≤ 1) (P : MvPolynomial σ R) : (bind₁ F P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hs))
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hF i))

private lemma total_degree_map_le10 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f P)

private lemma integral_trans_adjoin {A K : Type} [Field A] [Field K] [Algebra A K] {ι κ : Type} (z : ι → K)
    (u : κ → K) (x : K) (hz : ∀ i, IsIntegral (Algebra.adjoin A (Set.range u)) (z i))
    (hx : IsIntegral (Algebra.adjoin A (Set.range z)) x) : IsIntegral (Algebra.adjoin A (Set.range u)) x := by
  let R := Algebra.adjoin A (Set.range u)
  let S := Algebra.adjoin R (Set.range z)
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hz i)
  have hle : ∀ t ∈ Algebra.adjoin A (Set.range z), t ∈ S := fun t ht =>
    (Algebra.adjoin_le (s := Set.range z) (S := S.restrictScalars A) Algebra.subset_adjoin) ht
  let φ : Algebra.adjoin A (Set.range z) →+* S :=
    { toFun := fun t => ⟨t.1, hle t.1 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hxS : IsIntegral S x := by
    obtain ⟨p, hp, he⟩ := hx
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact he
  exact isIntegral_trans (R := R) (A := S) x hxS

private lemma exists_relation_of_pderiv_ne_zero {K : Type} [Field K] [CharZero K] {γ κ : Type} (A : IntermediateField ℚ K) (c : γ → K)
    (hMemA : ∀ i, c i ∈ A) (v : κ → K) (P : MvPolynomial (γ ⊕ κ) ℤ) (he : aeval (Sum.elim c v) P = 0) (i0 : κ)
    (hd : aeval (Sum.elim c v) (pderiv (.inr i0) P) ≠ 0) :
    ∃ Q : MvPolynomial κ A, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ aeval v Q = 0 := by
  classical
  let F : γ ⊕ κ → MvPolynomial κ A := Sum.elim (fun i => C ⟨c i, hMemA i⟩) X
  let φ : MvPolynomial (γ ⊕ κ) ℤ → MvPolynomial κ A := fun R => bind₁ F (map (algebraMap ℤ A) R)
  have hRealization : ∀ R, aeval v (φ R) = aeval (Sum.elim c v) R := by
    intro R
    simp only [φ]
    have hF : (fun s => aeval v (F s)) = Sum.elim c v := by
      funext s
      cases s <;> simp [F]
    rw [aeval_bind₁, aeval_map_algebraMap, hF]
  have hpd : ∀ R, pderiv i0 (φ R) = φ (pderiv (.inr i0) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [φ, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p n hp =>
      simp only [φ, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at hp ⊢
      rw [hp]
      cases n with
      | inl j => simp [F, pderiv_X]
      | inr j => by_cases h : j = i0 <;> simp [F, pderiv_X, h]
  refine ⟨φ P, fun h0 => hd ?_, ?_, by rw [hRealization, he]⟩
  · rw [← hRealization, ← hpd, h0, map_zero, map_zero]
  · refine (total_degree_bind_linear_le F ?_ _).trans (total_degree_map_le10 _ _)
    rintro (i | i)
    · simp [F]
    · simp [F]

private def multiIndexExponent {ι : Type} [Fintype ι] {D : ℕ} (β : ι → Fin (D + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)

private lemma multi_index_exponent_injective {ι : Type} [Fintype ι] {D : ℕ} : Function.Injective (multiIndexExponent (ι :=
    ι) (D := D)) := by
  intro β β' h
  funext i
  exact Fin.ext (by simpa [multiIndexExponent] using DFunLike.congr_fun h i)

private def mono {K : Type} [CommRing K] {ι : Type} [Fintype ι] (x : K) (z : ι → K) (N D : ℕ) :
    Fin N × (ι → Fin (D + 1)) → K :=
  fun p => x ^ (p.1 : ℕ) * ∏ i, z i ^ (p.2 i : ℕ)

private lemma aeval_mul_pow_mem_mono_span {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι]
    (z : ι → K) (x : K) (N D : ℕ) (q : MvPolynomial ι A) (hq : q.totalDegree ≤ D) (j : Fin N) :
    aeval z q * x ^ (j : ℕ) ∈ Submodule.span A (Set.range (mono x z N D)) := by
  classical
  rw [q.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsi : ∀ i, s i < D + 1 := fun i => Nat.lt_succ_of_le ((exponent_le_sum2 s i).trans ((le_totalDegree hs).trans hq))
  have : aeval z (monomial s (q.coeff s)) * x ^ (j : ℕ) =
      q.coeff s • mono x z N D (j, fun i => ⟨s i, hsi i⟩) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def, mono]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)


private lemma neg_pow_mem_span_of_monic_relation {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι] {r : ℕ}
    (z : ι → K) (ℓ : Fin r → ι → ℤ) (x : K) (D : ℕ) (W : Polynomial (MvPolynomial (Fin r) A))
    (hWAux : W.Monic) (hValid3 : ∀ k, (W.coeff k).totalDegree ≤ D)
    (hWEq8 : W.eval₂ (aeval fun k => ∑ i, (ℓ k i : K) * z i).toRingHom x = 0) :
    -x ^ W.natDegree ∈ Submodule.span A (Set.range (mono x z W.natDegree D)) := by
  classical
  let L : Fin r → MvPolynomial ι A := fun k => ∑ i, C (ℓ k i : A) * X i
  have hL : ∀ k, (L k).totalDegree ≤ 1 := fun k =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans (le_of_eq
        (by rw [totalDegree_C, totalDegree_X, zero_add])))
  have hLinearAux2 : (fun k => aeval z (L k)) = fun k => ∑ i, (ℓ k i : K) * z i := by
    funext k
    simp [L]
  have h2 : ∑ i ∈ Finset.range W.natDegree, aeval (fun k => ∑ i, (ℓ k i : K) * z i) (W.coeff i) * x ^ i +
      x ^ W.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hWAux.coeff_natDegree] at hWEq8
    simpa using hWEq8
  have hsum : -x ^ W.natDegree = ∑ j : Fin W.natDegree, aeval z (bind₁ L (W.coeff j)) * x ^ (j : ℕ) := by
    rw [← Finset.sum_range (fun j => aeval z (bind₁ L (W.coeff j)) * x ^ j)]
    simp only [aeval_bind₁, hLinearAux2]
    linear_combination (-1 : K) * h2
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    aeval_mul_pow_mem_mono_span z x _ D _ ((total_degree_bind_linear_le L hL _).trans (hValid3 j)) j

section Relation
variable {A : Type} [Field A] {ι : Type} [Fintype ι] [DecidableEq ι] {N D : ℕ} (a : Fin N × (ι → Fin (D + 1)) → A)

private def polynomialOfCoefficients3 (j : Fin N) : MvPolynomial ι A :=
  ∑ β, monomial (multiIndexExponent β) (a (j, β))

private def monicRelation : Polynomial (MvPolynomial ι A) :=
  Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (polynomialOfCoefficients3 a j) * Polynomial.X ^ (j : ℕ)

private lemma monic_relation_monic : (monicRelation a).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private lemma monic_relation_nat_degree : (monicRelation a).natDegree = N := by
  rw [monicRelation, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt _

private lemma monic_relation_coeff (k : ℕ) :
    (monicRelation a).coeff k = if h : k < N then polynomialOfCoefficients3 a ⟨k, h⟩ else if k = N then 1 else 0 := by
  simp only [monicRelation, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : k < N
  · have hk : k ≠ N := by omega
    simp only [h1, hk, ↓reduceDIte, ↓reduceIte, zero_add]
    rw [Fintype.sum_eq_single ⟨k, h1⟩ fun j hj => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
  · have hz : ∀ j : Fin N, (if k = (j : ℕ) then polynomialOfCoefficients3 a j else 0) = 0 := fun j => by
      have := j.isLt
      simp only [ite_eq_right_iff]
      intro h
      omega
    simp only [h1, ↓reduceDIte, hz, Finset.sum_const_zero, add_zero]

private lemma poly_of_bounded_coeffs_degree_le (j : Fin N) : (polynomialOfCoefficients3 a j).totalDegree ≤ Fintype.card ι * D := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc ∑ i, id (multiIndexExponent β i) = ∑ i, (β i : ℕ) := by simp [multiIndexExponent]
    _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (β i).isLt
    _ = Fintype.card ι * D := by simp

private lemma poly_coeff_zero_or_entry (j : Fin N) (s : ι →₀ ℕ) :
    (polynomialOfCoefficients3 a j).coeff s = 0 ∨ ∃ p, (polynomialOfCoefficients3 a j).coeff s = a p := by
  classical
  simp only [polynomialOfCoefficients3, coeff_sum, coeff_monomial]
  by_cases h : ∃ β : ι → Fin (D + 1), multiIndexExponent β = s
  · obtain ⟨β, rfl⟩ := h
    refine Or.inr ⟨(j, β), ?_⟩
    rw [Fintype.sum_eq_single β fun β' hβ' => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (multi_index_exponent_injective h) hβ'
  · refine Or.inl (Finset.sum_eq_zero fun β _ => ?_)
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd ⟨β, h'⟩ h

private lemma relation_coeff_zero_one_or_entry (k : ℕ) (s : ι →₀ ℕ) :
    ((monicRelation a).coeff k).coeff s = 0 ∨ ((monicRelation a).coeff k).coeff s = 1 ∨
      ∃ p, ((monicRelation a).coeff k).coeff s = a p := by
  classical
  rw [monic_relation_coeff]
  split_ifs with h1 h2
  · rcases poly_coeff_zero_or_entry a _ s with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [coeff_one]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · exact Or.inl (by simp)

private lemma monic_relation_coeff_degree_le (k : ℕ) :
    ((monicRelation a).coeff k).totalDegree ≤ Fintype.card ι * D := by
  rw [monic_relation_coeff]
  split_ifs
  · exact poly_of_bounded_coeffs_degree_le a _
  · simp
  · simp

private lemma monic_relation_eval_eq_zero {K : Type} [Field K] [Algebra A K] (z : ι → K) (x : K)
    (h : -x ^ N = ∑ p, algebraMap A K (a p) * mono x z N D p) :
    (monicRelation a).eval₂ (aeval z).toRingHom x = 0 := by
  have hc : ∀ j, aeval z (polynomialOfCoefficients3 a j) = ∑ β, algebraMap A K (a (j, β)) * ∏ i, z i ^ (β i : ℕ) := by
    intro j
    simp [polynomialOfCoefficients3, aeval_monomial, multiIndexExponent, Finsupp.prod_fintype]
  have hs : ∑ j : Fin N, aeval z (polynomialOfCoefficients3 a j) * x ^ (j : ℕ) = -x ^ N := by
    rw [h, Fintype.sum_prod_type]
    simp only [hc, Finset.sum_mul, mono]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [monicRelation, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hs]
  ring

end Relation

private theorem exists_bounded_monic_relation3 {G : ℕ → ℕ} (hG : Good G) (hDEq : MonicRelationDegreeBound) (hR : QuotientClosure G)
    (hStandard : RelativeSimpleRelationBound G) (hS : Span G) (hN : IntegralNormalization2 G) (E :
        IndependentParameterField) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K) (hc : E.StructuralData g c) (hz : E.StructuralData g z)
    (hx : AlgOfSize2 g E.y x) (hxi : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x) :
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G (G (G (G (G (G g))))) ∧
      (∀ k, (W.coeff k).totalDegree ≤ G (G (G (G (G (G g))))) ∧
        ∀ a, AlgOfSize2 (G (G (G (G (G (G g)))))) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0 := by
  classical
  have auxiliaryBlockCompatibility := succ_le_growth2 hG
  obtain ⟨r, ℓ, hu, hind, hint⟩ := hN E g γ ι c z hc hz
  have hxu := integral_trans_adjoin z _ x hint hxi
  have h1 := auxiliaryBlockCompatibility g
  have h2 := auxiliaryBlockCompatibility (G g)
  have h3 := auxiliaryBlockCompatibility (G (G g))
  have hw1 : E.StructuralData (G (G g)) (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · have := hu.2.1
      simp only [Fintype.card_option, Fintype.card_fin] at this ⊢
      omega
    · rintro (_ | k)
      · exact alg_of_size_mono2 (by omega) hx
      · exact alg_of_size_mono2 (by omega) (hu.2.2 k)
  have hOneLe : ¬ AlgebraicIndependent (gen c)
      (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) :=
    fun h => (AlgebraicIndependent.option_iff.1 h).2 hxu.isAlgebraic
  obtain ⟨P, hPb, hPe, i0, hNatDegEq⟩ :=
    hStandard E (G (G g)) γ (Option (Fin r)) c _ (graded_family_mono4 (by omega) hc) hw1 hOneLe
  obtain ⟨Q, hQNonneg, hQAux, hQe⟩ := exists_relation_of_pderiv_ne_zero (gen c) c
    (fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) _ P hPe i0 hNatDegEq
  obtain ⟨W, hWAux, hWAux3, hValid3, hWEq8⟩ :=
    hDEq (gen c) E.K (Fin r) _ x (G (G (G g))) Q hind hxu hQNonneg (hQAux.trans hPb.1) hQe
  have hmem := neg_pow_mem_span_of_monic_relation z ℓ x _ W hWAux hValid3 hWEq8
  set D := G (G (G g))
  set N := W.natDegree
  have hEq3 : g ≤ D := by omega
  have hcard := hz.2.1
  have h4 := auxiliaryBlockCompatibility D
  have h5 := auxiliaryBlockCompatibility (G D)
  have h6 := auxiliaryBlockCompatibility (G (G D))
  have hBoundD : (D + 2) ^ (D + 2) ≤ G D := hG.2 D
  have hsq : (D + 2) * (D + 2) ≤ (D + 2) ^ (D + 2) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : Fintype.card ι * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
  have hDLe : D + D * D ≤ (D + 2) * (D + 2) := by nlinarith
  have hdeg : N + Fintype.card ι * D ≤ G D :=
    calc N + Fintype.card ι * D ≤ D + D * D := Nat.add_le_add hWAux3 hm
      _ ≤ (D + 2) * (D + 2) := hDLe
      _ ≤ (D + 2) ^ (D + 2) := hsq
      _ ≤ G D := hBoundD
  have hw : ∀ l, AlgOfSize2 (G D) E.y ((fun o : Option ι => o.elim x z) l) := by
    rintro (_ | i)
    · exact alg_of_size_mono2 (by omega) hx
    · exact alg_of_size_mono2 (by omega) (hz.2.2 i)
  have hmono : ∀ p, AlgOfSize2 (G (G D)) E.y (mono x z N D p) := by
    intro p
    have hβ : ∑ i, (p.2 i : ℕ) ≤ Fintype.card ι * D :=
      calc ∑ i, (p.2 i : ℕ) ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (p.2 i).isLt
        _ = Fintype.card ι * D := by simp
    have hp1 := p.1.isLt
    have hs : ((Finsupp.equivFunOnFinite.symm fun o : Option ι => o.elim (p.1 : ℕ) fun i => (p.2 i : ℕ)).sum
        fun _ k => k) ≤ G D := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Option.elim_none, Option.elim_some]
      omega
    have := alg_of_size_aeval_monomial hR E _ hw _ 1 hs (by simp)
    convert this using 1
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [mono, Fintype.prod_option]
  have hneg : AlgOfSize2 (G (G D)) E.y (-x ^ N) := by
    have := alg_of_size_aeval_monomial hR E _ hw (Finsupp.single none N) (-1) (by simp; omega) (by simp)
    convert this using 1
    simp [aeval_monomial]
  have hFrameCond : E.StructuralData (G (G D)) (mono x z N D) := by
    refine ⟨by have := hc.1; omega, ?_, hmono⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hPowBound8 : (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have : N * (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 2) := by
      rw [show D + 2 = D + 1 + 1 by rfl, pow_succ']
      exact Nat.mul_le_mul (by omega) hPowBound8
    omega
  obtain ⟨a, ha, hsum⟩ := hS E (G (G D)) γ (Fin N × (ι → Fin (D + 1))) c (mono x z N D) (-x ^ N)
    (graded_family_mono4 (by omega) hc) hFrameCond hneg hmem
  let a' : Fin N × (ι → Fin (D + 1)) → gen c := fun p => ⟨a p, (ha p).1⟩
  refine ⟨monicRelation a', monic_relation_monic a', ?_, fun k => ⟨?_, fun s => ?_⟩, monic_relation_eval_eq_zero a' z x hsum⟩
  · rw [monic_relation_nat_degree]
    omega
  · refine (monic_relation_coeff_degree_le a' k).trans (hm.trans ?_)
    have : D * D ≤ G D := le_trans (by nlinarith) (hsq.trans hBoundD)
    omega
  · have hcst : ∀ e : ℤ, e.natAbs ≤ 1 → AlgOfSize2 (G (G (G D))) E.y (e : E.K) := fun e he => by
      simpa using alg_of_size_aeval_monomial hR E (g := G (G D)) (fun t : Empty => t.elim) (fun t => t.elim) 0 e
        (by simp) he
    rcases relation_coeff_zero_one_or_entry a' k s with h | h | ⟨p, h⟩
    · rw [h]
      simpa using hcst 0 (by simp)
    · rw [h]
      simpa using hcst 1 (by simp)
    · rw [h]
      exact (ha p).2

theorem integral_bound_of_span_and_norm : IntegralBoundOfNormalization := by
  intro G G' hL hDEq hR hStandard hS hN E g γ ι _ _ c z x hc hz hx hxi
  obtain ⟨W, hWAux, hWAux3, hValid3, hWEq8⟩ := exists_bounded_monic_relation3 hL.1 hDEq hR hStandard hS hN E g γ ι c z x hc hz hx hxi
  have hle : G (G (G (G (G (G g))))) ≤ G' g := by
    refine le_trans ?_ (hL.2 g)
    have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_succ b).trans (succ_le_growth2 hL.1 b)
    exact Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (show 6 ≤ 99 by norm_num) g
  exact ⟨W, hWAux, hWAux3.trans hle, fun k => ⟨(hValid3 k).1.trans hle, fun a => alg_of_size_mono2 hle ((hValid3 k).2 a)⟩, hWEq8⟩

end ArithmeticCore.V.Vojta.Size2
