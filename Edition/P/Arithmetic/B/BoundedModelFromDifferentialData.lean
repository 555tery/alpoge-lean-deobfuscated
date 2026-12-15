/- Reading edition
Collects closure properties of bounded integer polynomials, finds bounded monic integral
relations and bounded coordinates in power bases, and assembles these into a bounded model
from differential data.
-/

module
public import P.Arithmetic.I.IntegralMonicRelationsByClearingDenominators
public import P.Arithmetic.M.MinimalIntegralRelationOfPrimitiveElement
public import P.Arithmetic.R.RationalBaseChangeForNormalization
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta

section TranscendenceBasisAlgSize
variable {σ : Type}

theorem bounded_of_le6 {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

theorem bounded_C2 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m hm

theorem bounded_mul7 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) :
    Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_sum_and_prod3 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) ∧ Bounded2 (s.card * g) (∏ i ∈ s, f i) :=
  (polynomial_bound_properties2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

theorem univariate_bound_mono {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_of_le6 h (hq.2 k)⟩

end TranscendenceBasisAlgSize

theorem IndependentParameterField.StructuralData.mono' {E : IndependentParameterField} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.StructuralData g w) (h : g ≤ g') : E.StructuralData g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_of_size_mono2 h (hw.2.2 l)⟩

theorem exists_monic_integral_relations {G : ℕ → ℕ} (hG : Good G) (hInt : Size2.Integral G)
    (hQuot : Size2.Quot G) (E : IndependentParameterField) (s r : ℕ) (u : Fin r → E.K) (hu : E.StructuralData s u) {κ : Type}
    [Fintype κ] (x : κ → E.K) (hκ : Fintype.card κ ≤ s) (hx : ∀ l, AlgOfSize2 s E.y (x l))
    (hxi : ∀ l, IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (x l)) :
    ∃ (N : ℕ) (P : κ → Polynomial (MvPolynomial (Fin r) ℤ)), 0 < N ∧ N ≤ G^[9] s ∧
      ∀ l, (P l).Monic ∧ UnivariateCoefficientBound (G^[9] s) (P l) ∧
        (P l).eval₂ (aeval u).toRingHom ((N : E.K) * x l) = 0 := by
  classical
  have hr : r ≤ s := by simpa using hu.2.1
  have hc : ∀ s', s ≤ s' → E.StructuralData s' (Empty.elim : Empty → E.K) :=
    fun s' h => ⟨hu.1.trans h, by simp, fun e => e.elim⟩
  have hW := fun l => hInt E s Empty (Fin r) Empty.elim u (x l) (hc s le_rfl) hu (hx l) (hxi l)
  choose W hWMonic5 hDegLt13 hCoeffProps hWr using hW
  have hs1 : s ≤ G s := (Good.lowerTail hG s).le
  have hq : ∀ t : κ × ℕ × (Fin r →₀ ℕ), ∃ a b : ℤ, b ≠ 0 ∧
      (b : E.K) * (((W t.1).coeff t.2.1).coeff t.2.2 : E.K) = a ∧
      a.natAbs ≤ 2 ^ G (G s) ∧ b.natAbs ≤ 2 ^ G (G s) := fun t =>
    exists_int_fraction_of_quot_empty (hQuot E (G s) Empty Empty.elim _ (hc _ hs1)
      ((hCoeffProps t.1 t.2.1).2 t.2.2) (((W t.1).coeff t.2.1).coeff t.2.2).2)
  choose coeffNum coeffDen2 hfa3 hRatAux3 hqa hqb using hq
  set S : Finset (κ × ℕ × (Fin r →₀ ℕ)) :=
    Finset.univ ×ˢ (Finset.range (G s + 1) ×ˢ exponentBox3 r (G s)) with hS
  obtain ⟨N, hNPos34, hPolyEq6, hNSpec⟩ := exists_bounded_common_denominator4 S
    (fun t => (((W t.1).coeff t.2.1).coeff t.2.2 : E.K)) coeffNum coeffDen2 (G (G s))
    (fun t _ => hfa3 t) (fun t _ => hRatAux3 t) (fun t _ => hqa t) (fun t _ => hqb t)
  set B := G (G s) * S.card with hB
  have hz : ∀ l k a, ∃ z : ℤ, (z : E.K) = N * algebraMap (gen (Empty.elim : Empty → E.K)) E.K
      (((W l).coeff k).coeff a) ∧ z.natAbs ≤ 2 ^ B := by
    intro l k a
    by_cases h : (l, k, a) ∈ S
    · exact hNSpec _ h
    · have h0 : ((W l).coeff k).coeff a = 0 := by
        simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range,
          not_and_or] at h
        rcases h with hk | ha
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hDegLt13 l; omega)]
          simp
        · exact MvPolynomial.notMem_support_iff.mp fun hm =>
            ha (support_subset_exponentBox (hCoeffProps l k).1 hm)
      exact ⟨0, by simp [h0], by simp⟩
  have hP := fun l => exists_scaled_int_monic_relation u (W l) (hWMonic5 l) (x l) (hWr l) N (G s) B hPolyEq6
    (hDegLt13 l) (fun k => (hCoeffProps l k).1) (hz l)
  choose P hPm hPSpec15 hPb hPBound using hP
  have hOneLeG : 1 ≤ G^[1] s := by
    rw [Function.iterate_one]; have := Good.add_two_le_growth hG s; omega
  have hGStep3 : G s + 1 ≤ G^[2] s := Good.val_add_le hG (i := 1) le_rfl hOneLeG
  have hcard : S.card ≤ G^[5] s := by
    have e2 : (G s + 1) ^ r ≤ G^[3] s := Good.twice_pow_le hG hGStep3 (hr.trans (Good.le_growth_iterate hG 2 s))
    have hSuccLe5 : (G s + 1) * (exponentBox3 r (G s)).card ≤ G^[4] s :=
      Good.val_prod_le_add hG (Good.up hG hGStep3 (by norm_num)) ((card_exponentBox_le r (G s)).trans e2)
    have hCardLeG : Fintype.card κ * ((G s + 1) * (exponentBox3 r (G s)).card) ≤ G^[5] s :=
      Good.val_prod_le_add hG (hκ.trans (Good.le_growth_iterate hG 4 s)) hSuccLe5
    simpa [S, Finset.card_product] using hCardLeG
  have hBLe : B ≤ G^[6] s := Good.val_prod_le_add hG (Good.iterate_growth_le_tower hG (i := 2) (by norm_num) le_rfl) hcard
  have hTwoPowLe : 2 ^ B ≤ G^[7] s := Good.two_pow_le_growth hG hBLe
  have hProdLe : (r + B + 1) * (G s + 1) ≤ G^[9] s := by
    have e1 : r + B ≤ G^[7] s := Good.val_add_le hG (hr.trans (Good.le_growth_iterate hG 6 s)) hBLe
    have e2 : r + B + 1 ≤ G^[8] s := Good.val_add_le hG e1 ((Nat.one_le_two_pow).trans hTwoPowLe)
    have hSuccLe5 : G s + 1 ≤ G^[8] s := Good.up hG hGStep3 (by norm_num)
    exact Good.val_prod_le_add hG e2 hSuccLe5
  refine ⟨N, P, hNPos34, (hPolyEq6.trans hTwoPowLe).trans (Good.iterate_growth_le_tower hG (by norm_num) le_rfl), fun l =>
    ⟨hPm l, univariate_bound_mono hProdLe (hPb l), hPBound l⟩⟩

theorem exists_coordinate_realization {G : ℕ → ℕ} (hG : Good G) (hSpan4 : Size2.Span G) (hQuot : Size2.Quot G)
    (E : IndependentParameterField) (s m : ℕ) (θ x : E.K) (hθ : E.StructuralData s fun j : Fin m => θ ^ (j : ℕ))
    (hy : E.StructuralData s E.y) (hx : AlgOfSize2 s E.y x)
    (hmem : x ∈ Submodule.span (gen E.y) (Set.range fun j : Fin m => θ ^ (j : ℕ))) :
    ∃ (a : Fin m → E.K) (p q : Fin m → MvPolynomial E.τ ℤ), x = ∑ j, a j * θ ^ (j : ℕ) ∧
      ∀ j, AlgOfSize2 (G s) E.y (a j) ∧ Bounded2 (G (G s)) (p j) ∧ Bounded2 (G (G s)) (q j) ∧
        aeval E.y (q j) ≠ 0 ∧ aeval E.y (q j) * a j = aeval E.y (p j) := by
  obtain ⟨a, ha, hxa⟩ := hSpan4 E s E.τ (Fin m) E.y _ x hy hθ hx hmem
  have hq : ∀ j, QuotOfSize2 (G (G s)) E.y (a j) := fun j =>
    hQuot E (G s) E.τ E.y (a j) (IndependentParameterField.StructuralData.mono' hy (Good.lowerTail hG s).le) (ha j).2 (ha j).1
  choose p q hp hq' hqBound14 hpq using hq
  exact ⟨a, p, q, hxa, fun j => ⟨(ha j).2, hp j, hq' j, hqBound14 j, hpq j⟩⟩

theorem imported_model_of_size_estimates : ImportedModelOfSizeEstimates := by
  intro G G' hL hS hNLe hPL hPLAux E g ι _ w hw
  classical
  obtain ⟨⟨hMAux, hResult, hSize, -, hQuot, hSpan4, -, -, -, -, hInt, -⟩, -⟩ := hS
  have hG : Good G := hL.1
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have hIterMono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => Good.iterate_growth_le_tower hG h le_rfl
  have hLeIter : ∀ k, g ≤ G^[k] g := fun k => Good.le_growth_iterate hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := Good.add_two_le_growth hG (G^[k] g); omega
  have hc : ∀ s, g ≤ s → E.StructuralData s (Empty.elim : Empty → E.K) :=
    fun s h => ⟨hw.1.trans h, by simp, fun e => e.elim⟩
  obtain ⟨r, ℓ, hℓ, hGen, hind, hRel7⟩ := hNLe E g Empty ι Empty.elim w (hc g le_rfl) hw
  set u : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with huDef
  have hu : AlgebraicIndependent ℚ u := independent_rat_of_gen_empty2 hind
  have hr : r ≤ G g := by simpa using hGen.2.1
  have hGradedIter : ∀ k, 1 ≤ k → E.StructuralData (G^[k] g) u := fun k hk =>
    IndependentParameterField.StructuralData.mono' hGen (by simpa using hIterMono (i := 1) hk)
  have hw' : ∀ k, E.StructuralData (G^[k] g) w := fun k => IndependentParameterField.StructuralData.mono' hw (hLeIter k)
  obtain ⟨N, P, hNPos34, hPolyEq6, hP⟩ := exists_monic_integral_relations hG hInt hQuot E (G g) r u hGen w
    (hw.2.1.trans (Good.lowerTail hG g).le) (fun l => alg_of_size_mono2 (Good.lowerTail hG g).le (hw.2.2 l)) hRel7
  have hNLeG : N ≤ G^[10] g := hPolyEq6
  obtain ⟨n, hn, hprim⟩ := hPL E (G g) (Fin r) ι u w hGen (IndependentParameterField.StructuralData.mono' hw (Good.lowerTail hG g).le)
    fun l => algebraic_gen_of_integral_adjoin (hRel7 l)
  set ϑ : E.K := ∑ i, (n i : E.K) * w i with hComparisonStep
  set θ : E.K := ∑ l, (n l : E.K) * ((N : E.K) * w l) with hwDef2
  have hθ : θ = (N : E.K) * ϑ := by
    rw [hwDef2, hComparisonStep, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  set prim : MvPolynomial ι ℤ := ∑ l, C ((N : ℤ) * n l) * X l with hPrimDef
  have hPrimEval : aeval w prim = θ := by
    simp only [hPrimDef, hwDef2, map_sum, map_mul, aeval_X, eq_intCast, map_natCast, map_intCast]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hPrimBounded : Bounded2 (G^[13] g) prim := by
    have h1 : ∀ l, ((N : ℤ) * n l).natAbs ≤ 2 ^ G^[11] g := fun l => by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      refine (Good.val_prod_le_add hG hNLeG ((hn l).trans (hIterMono (i := 2) (by norm_num)))).trans
        (Nat.lt_two_pow_self).le
    refine bounded_of_le6 ?_ (bounded_linear_form _ _ h1)
    have e1 : G^[11] g + 1 ≤ G^[12] g := Good.val_add_le hG le_rfl (pos 10)
    exact Good.val_add_le hG e1 ((hw.2.1.trans (hLeIter 12)))
  obtain ⟨M, hMMonic, hM⟩ := exists_monic_dvd_iff_sum_is_root hu (fun l => (N : E.K) * w l) n P (fun l => (hP l).1)
    fun l => (hP l).2.2
  change ∀ q : Polynomial (MvPolynomial (Fin r) ℤ), q.eval₂ (aeval u).toRingHom θ = 0 ↔ M ∣ q
    at hM
  have hMRoot : M.eval₂ (aeval u).toRingHom θ = 0 := (hM M).2 dvd_rfl
  have hIntegral : IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) θ := by
    refine IsIntegral.sum _ fun l _ => ?_
    refine IsIntegral.mul ?_ (IsIntegral.mul ?_ (hRel7 l))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((n l : ℤ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
    · simpa using isIntegral_algebraMap
        (R := Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) (A := E.K)
        (x := ((N : ℕ) : Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)))
  have hPowSize : ∀ j, j ≤ G^[23] g → AlgOfSize2 (G^[25] g) E.y (θ ^ j) := fun j hj => by
    have hb : Bounded2 (G^[24] g) (prim ^ j) :=
      bounded_of_le6 (Good.val_prod_le_add hG hj (hIterMono (i := 13) (j := 23) (by norm_num)))
        (bounded_pow4 hPrimBounded j)
    rw [← it]
    refine (hResult E (G^[24] g) ι).1 w _ (fun l => (hw' 24).2.2 l) ⟨prim ^ j, 1, hb, ?_, by simp, ?_⟩
    · simpa using bounded_C2 (σ := ι) (g := G^[24] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [hPrimEval]
  have hAlgSize : AlgOfSize2 (G^[14] g) E.y θ := by
    rw [← it]
    refine (hResult E (G^[13] g) ι).1 w θ (fun l => (hw' 13).2.2 l) ⟨prim, 1, hPrimBounded, ?_, by simp, ?_⟩
    · simpa using bounded_C2 (σ := ι) (g := G^[13] g) 1 (by simp [Nat.one_le_two_pow])
    · simp [hPrimEval]
  obtain ⟨baseMap4, hBaseMap, hInterp5, -, hBaseSpec⟩ := exists_monic_integral_relations hG hInt hQuot E (G^[14] g) r u
    (hGradedIter 14 (by norm_num)) (fun _ : Unit => θ) (by simpa using pos 13)
    (fun _ => hAlgSize) fun _ => hIntegral
  have hm : M.natDegree ≤ G^[23] g := by
    refine (minimal_natDegree_le_of_scaled_root u M θ hM (hBaseMap ()) (hBaseSpec ()).1 baseMap4 hInterp5.ne' (hBaseSpec ()).2.2).trans ?_
    have := (hBaseSpec ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have hIntegralSize : ∀ x : E.K, AlgOfSize2 (G^[25] g) E.y x →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range u)) x →
      AlgOfSize2 (G^[26] g) u x := fun x hx hxi => by
    rw [← it]
    refine hSize E (G^[25] g) (Option (Fin r)) (fun o => o.elim x u) ⟨(hw' 25).1, ?_, ?_⟩
      (not_algebraic_independent_of_integral hxi)
    · simpa using Good.val_add_le hG (hr.trans (hIterMono (i := 1) (j := 24) (by norm_num))) (pos 23)
    · rintro (_ | k)
      · exact hx
      · exact (hGradedIter 25 (by norm_num)).2.2 k
  let E' : IndependentParameterField := { K := E.K, τ := Fin r, y := u, indep := hu }
  have hCardLe25 : Fintype.card E'.τ ≤ G^[26] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (hIterMono (i := 1) (j := 26) (by norm_num))
  have hGraded : E'.StructuralData (G^[26] g) E'.y :=
    ⟨hCardLe25, hCardLe25, fun k => alg_of_size_mono2 (pos 25) (alg_of_size_one_parameter u k)⟩
  have hGradedPow : E'.StructuralData (G^[26] g) fun j : Fin M.natDegree => θ ^ (j : ℕ) :=
    ⟨hGraded.1, by simpa using hm.trans (hIterMono (i := 23) (j := 26) (by norm_num)), fun j =>
      hIntegralSize _ (hPowSize j (by have := j.2; omega)) (hIntegral.pow _)⟩
  have hAdjoinMem : ∀ x ∈ IntermediateField.adjoin (gen u) {ϑ},
      x ∈ Submodule.span (gen u) (Set.range fun j : Fin M.natDegree => θ ^ (j : ℕ)) :=
    fun x hx => mem_span_powers_of_mem_adjoin_scaled u M hMMonic θ hMRoot N hNPos34.ne' ϑ hθ x hx
  have hPowMem : θ ^ M.natDegree ∈ IntermediateField.adjoin (gen u) {ϑ} := by
    rw [hθ]
    exact pow_mem (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ _)) _
  obtain ⟨a, p, q, hCoeffEq, hCoeffBound⟩ := exists_coordinate_realization hG hSpan4 hQuot E' (G^[26] g) M.natDegree θ
    (θ ^ M.natDegree) hGradedPow hGraded
    (hIntegralSize _ (hPowSize M.natDegree hm) (hIntegral.pow _)) (hAdjoinMem _ hPowMem)
  have ha : ∀ j, a j = -aeval u (M.coeff j) := by
    have h0 := coeffs_eq_zero_of_power_combination_zero u M hMMonic θ hM (fun j => a j + aeval u (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (hCoeffBound j).2.2.2.1)
      (fun j => by
        have h := (hCoeffBound j).2.2.2.2
        change aeval u (q j) * a j = aeval u (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hCoeffEq, pow_natDegree_eq_neg_lower_sum u M hMMonic θ hMRoot]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have hCoeffBounded : ∀ j : Fin M.natDegree, Bounded2 (G^[29] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize2 (G^[28] g) E'.y (-a j) := by
      rw [← it]; exact (hMAux E' (G^[27] g) (a j) (a j) (by rw [← it]; exact (hCoeffBound j).1)
        (by rw [← it]; exact (hCoeffBound j).1)).2.2.1
    rw [← it]
    refine hPLAux E' (G^[28] g) (M.coeff j) (hCardLe25.trans (hIterMono (by norm_num))) ?_
    simpa [E', ha] using h1
  have hRepr : ∀ l, ∃ (a : Fin M.natDegree → E.K) (p q : Fin M.natDegree → MvPolynomial (Fin r) ℤ),
      w l = ∑ j, a j * θ ^ (j : ℕ) ∧ ∀ j, Bounded2 (G^[28] g) (p j) ∧ Bounded2 (G^[28] g) (q j) ∧
        aeval u (q j) ≠ 0 ∧ aeval u (q j) * a j = aeval u (p j) := fun l => by
    obtain ⟨a, p, q, hx, h⟩ := exists_coordinate_realization hG hSpan4 hQuot E' (G^[26] g) M.natDegree θ (w l) hGradedPow
      hGraded (hIntegralSize _ (alg_of_size_mono2 (hLeIter 25) (hw.2.2 l)) (hRel7 l)) (hAdjoinMem _ (hprim l))
    refine ⟨a, p, q, hx, fun j => ⟨?_, ?_, (h j).2.2.2.1, (h j).2.2.2.2⟩⟩
    · rw [← it, ← it]; exact (h j).2.1
    · rw [← it, ← it]; exact (h j).2.2.1
  choose a' p' q' hDecompose hpq' using hRepr
  set den : MvPolynomial (Fin r) ℤ := ∏ t : ι × Fin M.natDegree, q' t.1 t.2 with hDenDef
  set num : ι → Polynomial (MvPolynomial (Fin r) ℤ) := fun l => ∑ j : Fin M.natDegree,
    Polynomial.C (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) * Polynomial.X ^ (j : ℕ)
    with hHDef3
  set base : Fin r → MvPolynomial ι ℤ := fun k => ∑ i, C (ℓ k i) * X i with hbaseDef
  have hAevalComp : (aeval w).comp (aeval base) = (aeval u : MvPolynomial (Fin r) ℤ →ₐ[ℤ] E.K) :=
    MvPolynomial.algHom_ext fun k => by
      simp [hbaseDef, huDef, map_sum, map_mul, aeval_X]
  have hcomp : ∀ p, aeval w (aeval base p) = aeval u p := fun p => AlgHom.congr_fun hAevalComp p
  have key : ∀ (P₀ : Polynomial (MvPolynomial (Fin r) ℤ)) (x : MvPolynomial ι ℤ),
      aeval w (P₀.eval₂ (aeval base).toRingHom x) = P₀.eval₂ (aeval u).toRingHom (aeval w x) := by
    intro P₀ x
    have h := Polynomial.hom_eval₂ P₀ (aeval base).toRingHom (aeval w).toRingHom x
    have h2 : (aeval w).toRingHom.comp (aeval base).toRingHom = (aeval u).toRingHom :=
      RingHom.ext hcomp
    rw [h2] at h
    exact h
  have hCardLe : Fintype.card (ι × Fin M.natDegree) ≤ G^[24] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Good.val_prod_le_add hG (hw.2.1.trans (hLeIter 23)) hm
  have hden : Bounded2 (G^[29] g) den :=
    bounded_of_le6 (Good.val_prod_le_add hG (Good.up hG hCardLe (by norm_num)) le_rfl)
      (bounded_sum_and_prod3 Finset.univ _ fun t _ => (hpq' t.1 t.2).2.1).2
  have hTermBounded : ∀ l j, Bounded2 (G^[30] g) (p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) :=
    fun l j => by
      have h1 := (bounded_sum_and_prod3 (Finset.univ.erase (l, j)) (fun t => q' t.1 t.2)
        fun t _ => (hpq' t.1 t.2).2.1).2
      have h2 : (Finset.univ.erase (l, j)).card * G^[28] g ≤ G^[29] g :=
        Good.val_prod_le_add hG (((Finset.card_erase_le).trans (by simp)).trans
          (Good.up hG hCardLe (by norm_num))) le_rfl
      exact bounded_of_le6 (Good.val_add_le hG (hIterMono (by norm_num)) h2)
        (bounded_mul7 (hpq' l j).1 h1)
  have hnum : ∀ l, UnivariateCoefficientBound (G^[31] g) (num l) := fun l => by
    refine ⟨?_, fun k => ?_⟩
    · refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.2.le).trans
        (hm.trans (hIterMono (by norm_num)))
    · simp only [hHDef3, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h := (bounded_sum_and_prod3 (σ := Fin r) (g := G^[30] g) Finset.univ
        (fun j : Fin M.natDegree => if k = (j : ℕ) then
          p' l j * ∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2 else 0) fun j _ => by
            split_ifs
            · exact hTermBounded l j
            · exact (polynomial_bound_properties2 (Fin r) (Fin r) (G^[30] g) 0 0 0).2.1).1
      refine bounded_of_le6 ?_ h
      rw [Finset.card_univ, Fintype.card_fin]
      exact Good.val_add_le hG le_rfl (hm.trans (hIterMono (by norm_num)))
  have hMb : UnivariateCoefficientBound (G^[29] g) M := by
    refine ⟨hm.trans (hIterMono (by norm_num)), fun k => ?_⟩
    rcases lt_trichotomy k M.natDegree with hk | hk | hk
    · exact hCoeffBounded ⟨k, hk⟩
    · rw [hk, hMMonic.coeff_natDegree]
      exact bounded_C2 1 (Nat.one_le_two_pow)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact (polynomial_bound_properties2 (Fin r) (Fin r) (G^[29] g) 0 0 0).2.1
  have hbase : ∀ k, Bounded2 (G^[3] g) (base k) := fun k => by
    refine bounded_of_le6 ?_
      (bounded_linear_form (ℓ k) (G g) fun i => (hℓ k i).trans Nat.lt_two_pow_self.le)
    exact Good.val_add_le hG (Good.val_add_le hG (i := 1) le_rfl (pos 0)) (hw.2.1.trans (hLeIter 2))
  have hLiftLe2 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => Lift.le hL hx hi
  refine ⟨⟨r, base, prim, N, P, M, den, num,
    ⟨hLiftLe2 (i := 1) hr (by norm_num), hLiftLe2 hNLeG (by norm_num),
      fun k => bounded_of_le6 (hLiftLe2 le_rfl (by norm_num)) (hbase k),
      bounded_of_le6 (hLiftLe2 le_rfl (by norm_num)) hPrimBounded,
      fun l => ⟨univariate_bound_mono (hLiftLe2 (i := 10) le_rfl (by norm_num)) (hP l).2.1,
        univariate_bound_mono (hLiftLe2 le_rfl (by norm_num)) (hnum l)⟩,
      univariate_bound_mono (hLiftLe2 le_rfl (by norm_num)) hMb,
      bounded_of_le6 (hLiftLe2 le_rfl (by norm_num)) hden⟩,
    ?_, hNPos34, fun l => (hP l).1, ?_, hMMonic, ?_, ?_, ?_⟩⟩
  · convert hu using 1
    funext k
    simp [hbaseDef, huDef, map_sum, map_mul, aeval_X]
  · intro l
    rw [RingHom.mem_ker, key]
    have h : aeval w (N • (X l : MvPolynomial ι ℤ)) = (N : E.K) * w l := by
      simp [nsmul_eq_mul]
    rw [h]
    exact (hP l).2.2
  · intro q₀
    rw [RingHom.mem_ker, key, hPrimEval]
    exact hM q₀
  · intro h
    have h1 := congrArg (aeval u) h
    rw [hDenDef, map_prod, map_zero] at h1
    exact (Finset.prod_ne_zero_iff.mpr fun t _ => (hpq' t.1 t.2).2.2.1) h1
  · intro l
    rw [RingHom.mem_ker, map_sub, map_mul, hcomp, aeval_X, key, hPrimEval, sub_eq_zero,
      hDecompose l, Finset.mul_sum]
    simp only [hHDef3, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd : aeval u den =
        aeval u (q' l j) * aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2) := by
      rw [← map_mul, hDenDef]
      exact congrArg _ (Finset.mul_prod_erase Finset.univ
        (fun t : ι × Fin M.natDegree => q' t.1 t.2)
        (Finset.mem_univ (l, j))).symm
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    rw [hd, map_mul]
    linear_combination (aeval u (∏ t ∈ Finset.univ.erase (l, j), q' t.1 t.2)) * θ ^ (j : ℕ) *
      (hpq' l j).2.2.2

end ArithmeticCore.Specialization12
