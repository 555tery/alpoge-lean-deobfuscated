/- Reading edition
Develops closure of algebraic size under inverses and signed power products, valuation
factorization of root products and a power relation lemma, then proves the root size
reduction statement.
-/

module
public import P.Vojta.H.HeightTransferAndDerivationBounds
public import P.Vojta.S.SimpleExtensionLogDerivativeBounds
public import P.Vojta.A.AmbientTensorValuationExtension
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.Vojta ArithmeticCore.V.TensorValuationExtension ArithmeticCore.V.TensorValuationExtension.ForwardStep ArithmeticCore.V.LogJacobianBounds MvPolynomial PolynomialBoundProperties
open Fintype (card)

namespace TranscendentalDerivationExtension

theorem algOfSize_mono14 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, polynomial_bound_mono h hb, he⟩

variable {G : ℕ → ℕ} {E : IndependentParameterField} {g : ℕ}

theorem algOfSize_iterate_mono2 (hG : Good G) {i j : ℕ} {x : E.K} (hx : AlgOfSize2 (G^[i] g) E.y x) (hij : i ≤ j) :
    AlgOfSize2 (G^[j] g) E.y x :=
  algOfSize_mono14 (hG.iterate_growth_le_tower hij le_rfl) hx

theorem algOfSize_add (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

theorem algOfSize_mul (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

theorem algOfSize_neg (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a) :
    AlgOfSize2 (G^[i + 1] g) E.y (-a) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.1

theorem bounded_inv2 (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a) :
    AlgOfSize2 (G^[i + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

theorem algOfSize_sub (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 2] g) E.y (a - b) := by
  rw [sub_eq_add_neg]
  exact algOfSize_add hA (algOfSize_iterate_mono2 hG ha (Nat.le_succ i)) (algOfSize_neg hA hb)

theorem algOfSize_div (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) {i : ℕ} {a b : E.K} (ha : AlgOfSize2 (G^[i] g) E.y a)
    (hb : AlgOfSize2 (G^[i] g) E.y b) : AlgOfSize2 (G^[i + 2] g) E.y (a / b) := by
  rw [div_eq_mul_inv]
  exact algOfSize_mul hA (algOfSize_iterate_mono2 hG ha (Nat.le_succ i)) (bounded_inv2 hA hb)

theorem zpow_eq_div_toNat {K : Type} [Field K] (u : K) (m : ℤ) : u ^ m = u ^ m.toNat / u ^ (-m).toNat := by
  rcases le_or_gt 0 m with hm | hm
  · have h1 : (-m).toNat = 0 := by omega
    rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hm]
  · have h1 : m.toNat = 0 := by omega
    rw [h1, pow_zero, one_div, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]

theorem prod_map_bind_replicate {K : Type} [CommMonoid K] (R : Finset K) (e : K → ℕ) (h : K → K) :
    ((R.val.bind fun β => Multiset.replicate (e β) β).map h).prod = ∏ β ∈ R, h β ^ e β := by
  rw [Multiset.map_bind, Multiset.prod_bind, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun β _ => ?_
  rw [Multiset.map_replicate, Multiset.prod_replicate]

theorem card_bind_replicate_le {K : Type} (R : Finset K) (e : K → ℕ) (B : ℕ) (he : ∀ β ∈ R, e β ≤ B) :
    Multiset.card (R.val.bind fun β => Multiset.replicate (e β) β) ≤ R.card * B := by
  rw [Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [← Finset.sum_eq_multiset_sum]
  simpa using Finset.sum_le_card_nsmul R e B he

theorem mem_of_mem_bind_replicate {K : Type} {R : Finset K} {e : K → ℕ} {β : K}
    (h : β ∈ R.val.bind fun β => Multiset.replicate (e β) β) : β ∈ R := by
  obtain ⟨γ, hγ, hβ⟩ := Multiset.mem_bind.1 h
  rw [Multiset.eq_of_mem_replicate hβ]
  exact hγ

theorem alg_of_size_mul_zpow_prod (hG : Good G) (hResult2 : Size2.QuotientClosure G) {i : ℕ} (hi : 3 ≤ i) (a : E.K) (w : E.K → E.K)
    (R : Finset E.K) (n : E.K → ℤ) (ha : AlgOfSize2 (G^[i] g) E.y a) (h1 : AlgOfSize2 (G^[i] g) E.y 1)
    (hw : ∀ β ∈ R, AlgOfSize2 (G^[i] g) E.y (w β) ∧ w β ≠ 0) (hR : R.card ≤ G g)
    (hn : ∀ β ∈ R, (n β).natAbs ≤ G g) :
    AlgOfSize2 (G^[i + 1] g) E.y (a * (∏ β ∈ R, w β ^ (n β).toNat) / ∏ β ∈ R, w β ^ (-n β).toNat) := by
  classical
  let W : Option E.K → E.K := fun o => o.elim a fun z => if z ∈ R then w z else 1
  have hW : ∀ l, AlgOfSize2 (G^[i] g) E.y (W l) := by
    rintro (_ | z)
    · exact ha
    · by_cases hz : z ∈ R
      · simpa [W, hz] using (hw z hz).1
      · simpa [W, hz] using h1
  have hAct : R.card * G g ≤ G^[2] g := hG.val_prod_le_add (i := 1) hR le_rfl
  have hProductSqBound : ∀ e : E.K → ℕ, (∀ β ∈ R, e β ≤ G g) →
      Bounded2 (G^[2] g) (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) := by
    intro e he
    refine polynomial_bound_mono hAct (bounded_prod17 R _ fun β hβ => polynomial_bound_mono ?_ (bounded_pow (bounded_X (some β)) (e β)))
    simpa using he β hβ
  have hpos : ∀ β ∈ R, (n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have hneg : ∀ β ∈ R, (-n β).toNat ≤ G g := fun β hβ => by have := hn β hβ; omega
  have h3 : 1 + G^[2] g ≤ G^[i] g := by
    have h2 : 1 ≤ G^[2] g := by have := hG.add_le_iterate 2 g; omega
    exact (hG.val_add_le h2 le_rfl).trans (hG.iterate_growth_le_tower hi le_rfl)
  have hnum : Bounded2 (G^[i] g) (X none * ∏ β ∈ R, X (some β) ^ (n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    polynomial_bound_mono h3 (bounded_mul44 (bounded_X none) (hProductSqBound _ hpos))
  have hden : Bounded2 (G^[i] g) (∏ β ∈ R, X (some β) ^ (-n β).toNat : MvPolynomial (Option E.K) ℤ) :=
    polynomial_bound_mono ((Nat.le_add_left _ 1).trans h3) (hProductSqBound _ hneg)
  have hDenAux : ∏ β ∈ R, w β ^ (-n β).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun β hβ => pow_ne_zero _ (hw β hβ).2
  have hWAux4 : ∀ (e : E.K → ℕ), aeval W (∏ β ∈ R, X (some β) ^ e β : MvPolynomial (Option E.K) ℤ) =
      ∏ β ∈ R, w β ^ e β := by
    intro e
    rw [map_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    simp [W, hβ]
  rw [Function.iterate_succ_apply']
  refine (hResult2 E (G^[i] g) (Option E.K)).1 W _ hW ⟨_, _, hnum, hden, ?_, ?_⟩
  · rw [hWAux4]
    exact hDenAux
  · rw [hWAux4, map_mul, hWAux4, aeval_X]
    simp only [W, Option.elim]
    field_simp

section Valuation
variable {M : Type} [Field M] {O : ValuationSubring M} {x a₀ : M}

theorem valuation_prod_sub_factor (s : Multiset M)
    (hApproxDist : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n ≤ Multiset.card s, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (comparisonFactor O x a₀ 1)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hns, hn⟩ := ih fun c hc => hApproxDist c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn, Multiset.card_cons]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, hns.trans (Nat.le_succ _), ?_⟩
      rw [comparison_factor_eq_sub h, valuation_sub_eq_center_sub h]
      ac_rfl
    · refine ⟨n + 1, Nat.succ_le_succ hns, ?_⟩
      rw [comparison_factor_eq_scale h, valuation_sub_eq_approx_dist (hApproxDist a (Multiset.mem_cons_self a s)) h, map_one,
        one_mul, pow_succ]
      ac_rfl

end Valuation

theorem eq_one_of_pow_relation {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m B : ℕ} (hδ : δ ≠ 0)
    (hn : n ≤ B) (hm : m ≤ B) (h : y * δ ^ n = δ ^ m)
    (hNonzero : ∀ k : ℕ, 0 < k → k ≤ B → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (hNonzero k hk (by omega)).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (hNonzero (k + 1) k.succ_pos (by omega)).2

theorem pow_ne_valuation_of_no_small_value (hG : Good G) (hA : Size2.ArithmeticSizeBounds G) (hRoot : AlgebraicRootSizeBound G) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (K₀ : IntermediateField ℚ E.K) [IsAlgClosed K₀] (hτ : card E.τ ≤ g)
    (h0 : AlgOfSize2 (G^[1] g) E.y 0) (h1 : AlgOfSize2 (G^[1] g) E.y 1) {f : E.K} (hfK : f ∈ K₀)
    (hFrameEstimate : AlgOfSize2 (G^[4] g) E.y f) {δ : O.ValueGroup}
    (hnone : ∀ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z → O.valuation z ≠ δ) (k : ℕ) (hk : 0 < k) (hCancels3 : k ≤ G^[2] g) :
    δ ^ k ≠ O.valuation f ∧ δ ^ k ≠ (O.valuation f)⁻¹ := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨f, hfK⟩ : K₀) hk
  have hr' : (r : E.K) ^ k = f := by simpa using congrArg (fun t : K₀ => (t : E.K)) hr
  have hermitian_pairing_neg_left : AlgOfSize2 (G^[5] g) E.y (-f) := algOfSize_neg hA hFrameEstimate
  have hrs : AlgOfSize2 (G^[6] g) E.y (r : E.K) := by
    rw [Function.iterate_succ_apply']
    refine hRoot E (G^[5] g) (Polynomial.X ^ k - Polynomial.C f) r ?_ (Polynomial.X_pow_sub_C_ne_zero hk f) ?_ ?_ ?_
    · exact hτ.trans (hG.le_growth_iterate 5 g)
    · rw [Polynomial.natDegree_X_pow_sub_C]
      exact hCancels3.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
    · intro j
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs with hjk hj0 hj0
      · omega
      · simpa using algOfSize_iterate_mono2 hG h1 (by norm_num : 1 ≤ 5)
      · simpa using hermitian_pairing_neg_left
      · simpa using algOfSize_iterate_mono2 hG h0 (by norm_num : 1 ≤ 5)
    · simp [hr']
  constructor
  · intro heq
    refine hnone r r.2 (algOfSize_iterate_mono2 hG hrs (by norm_num)) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, hr', heq]
  · intro heq
    refine hnone (r : E.K)⁻¹ (inv_mem r.2) (bounded_inv2 hA hrs) ?_
    refine (pow_left_inj₀ zero_le zero_le hk.ne').1 ?_
    rw [← map_pow, inv_pow, hr', map_inv₀, heq]

end TranscendentalDerivationExtension

open TranscendentalDerivationExtension

theorem root_size_statement_holds : TranscendentalExtensionReduction := by
  intro dual G G' hL hEstimates alg_of_size_finite_card_le2 hRoot factor E _ O g γ _ c hc hStepError strict D hD
  classical
  obtain ⟨hA, hResult2, -⟩ := hEstimates
  have hG : Good G := hL.1
  let K₀ : IntermediateField ℚ E.K := relativeAlgebraicClosure2 (gen (c ∘ some))
  have : IsAlgClosed K₀ := is_alg_closed_relative_closure _
  have hτ : card E.τ ≤ g := hc.1
  have hxs : AlgOfSize2 g E.y (c none) := hc.2.2 none
  have h0 : AlgOfSize2 (G^[1] g) E.y 0 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 0 (by simp)
  have h1 : AlgOfSize2 (G^[1] g) E.y 1 := by
    simpa using (hA E g (c none) (c none) hxs hxs).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
  have hxK : c none ∉ K₀ := fun h => hStepError (mem_relative_algebraic_closure_iff.1 h)
  obtain ⟨definableMapFamily, hDiscNe2, hDualSpec3⟩ := exists_derivation_of_transcendental dual K₀ fun h => hxK (mem_of_isAlgebraic_of_isAlgClosed K₀ h)
  have hxa : ∀ a ∈ K₀, c none - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  have hfin : {z | z ∈ K₀ ∧ AlgOfSize2 (G^[1] g) E.y z}.Finite :=
    (alg_of_size_finite_card_le2 E (G g) (hτ.trans (hG.le_growth_iterate 1 g))).1.subset fun z hz => hz.2
  obtain ⟨a₀, ⟨haZeroMemBase, haZeroAlg⟩, ha₀⟩ :=
    Set.exists_min_image _ (fun z => O.valuation (c none - z)) hfin ⟨0, zero_mem _, h0⟩
  have hValOne : O.valuation (c none - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hxa a₀ haZeroMemBase)
  obtain ⟨b, hKAux, hbs, hNonneg6, hValCases⟩ : ∃ b ∈ K₀, AlgOfSize2 (G^[7] g) E.y b ∧ b ≠ 0 ∧
      (O.valuation b = O.valuation (c none - a₀) ∨
        (b = 1 ∧ ∀ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z → O.valuation z ≠ O.valuation (c none - a₀))) := by
    by_cases hex : ∃ z ∈ K₀, AlgOfSize2 (G^[7] g) E.y z ∧ O.valuation z = O.valuation (c none - a₀)
    · obtain ⟨z, hAlgebraic, hzs, hValNe⟩ := hex
      refine ⟨z, hAlgebraic, hzs, fun h => hValOne ?_, Or.inl hValNe⟩
      rw [← hValNe, h, map_zero]
    · push Not at hex
      exact ⟨1, one_mem _, algOfSize_iterate_mono2 hG h1 (by norm_num), one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  obtain ⟨D', hMapDPrime, hDPrimeX⟩ : ∃ D' : Derivation ℚ E.K E.K, (∀ z ∈ K₀, D' z = D z) ∧
      D' (c none) = D a₀ + (c none - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (c none - a₀) * (D b / b) - D (c none)) • definableMapFamily, fun z hz => by simp [hDiscNe2 z hz],
      by simp [hDualSpec3]⟩
  rw [← hMapDPrime a₀ haZeroMemBase, ← hMapDPrime b hKAux] at hDPrimeX
  have hDPrimeBound2 : ∀ z ∈ K₀, AlgOfSize2 (G^[9] g) E.y z → LogDerivBounded O strict D' z := by
    intro z hz hzs
    unfold LogDerivBounded
    rw [hMapDPrime z hz]
    exact hD z (mem_relative_algebraic_closure_iff.1 hz) (algOfSize_mono14 (hL.le le_rfl (by norm_num)) hzs)
  refine ⟨D', fun z hz => hMapDPrime z (le_relative_algebraic_closure _ hz), fun f hf hFrameEstimate => ?_⟩
  by_cases hfNeZero2 : f = 0
  · subst hfNeZero2
    simp [LogDerivBounded]
  obtain ⟨a, R, n, hfac, hFactorBounds, has_transfer, haK, hRK⟩ := factor E g γ c f hc hf hfNeZero2 hFrameEstimate
  have haMemBase : a ∈ K₀ := mem_relative_algebraic_closure_iff.2 haK
  have hRootsMemBase : ∀ β ∈ R, β ∈ K₀ := fun β hβ => mem_relative_algebraic_closure_iff.2 (hRK β hβ).1
  have hn : ∀ β ∈ R, (n β).natAbs ≤ G g := fun β hβ => (hRK β hβ).2
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hfNeZero2 (by rw [hfac, zero_mul])
  have hSubAlgBound : ∀ β ∈ R, AlgOfSize2 (G^[3] g) E.y (a₀ - β) := fun β hβ => algOfSize_sub hG hA haZeroAlg (hFactorBounds.2 β hβ)
  let P : Multiset E.K := R.val.bind fun β => Multiset.replicate (n β).toNat β
  let Q : Multiset E.K := R.val.bind fun β => Multiset.replicate (-n β).toNat β
  have hPR : ∀ β ∈ P + Q, β ∈ R := fun β hβ => (Multiset.mem_add.1 hβ).elim mem_of_mem_bind_replicate mem_of_mem_bind_replicate
  have hProductSqBound : ∀ h : E.K → E.K, a * (P.map h).prod / (Q.map h).prod =
      a * (∏ β ∈ R, h β ^ (n β).toNat) / ∏ β ∈ R, h β ^ (-n β).toNat := fun h => by
    rw [prod_map_bind_replicate, prod_map_bind_replicate]
  have hCardFormula : Multiset.card P ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.val_prod_le_add (i := 1) hFactorBounds.1 le_rfl)
  have hIndexCard : Multiset.card Q ≤ G^[2] g :=
    (card_bind_replicate_le R _ (G g) fun β hβ => by have := hn β hβ; omega).trans (hG.val_prod_le_add (i := 1) hFactorBounds.1 le_rfl)
  have hf' : f = a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod := by
    rw [hProductSqBound, hfac, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    exact Finset.prod_congr rfl fun β _ => zpow_eq_div_toNat _ _
  have hApproxDist : ∀ β ∈ P + Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) := fun β hβ =>
    ha₀ β ⟨hRootsMemBase β (hPR β hβ), hFactorBounds.2 β (hPR β hβ)⟩
  have hLogBound : ∀ β ∈ P, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => hApproxDist β (Multiset.mem_add.2 (Or.inl hβ))
  have hnLeQ2 : ∀ β ∈ Q, O.valuation (c none - a₀) ≤ O.valuation (c none - β) :=
    fun β hβ => hApproxDist β (Multiset.mem_add.2 (Or.inr hβ))
  have hFactorMem5 : ∀ β ∈ R, comparisonFactor O (c none) a₀ b β ∈ K₀ := by
    intro β hβ
    unfold comparisonFactor
    split_ifs
    · exact sub_mem haZeroMemBase (hRootsMemBase β hβ)
    · exact hKAux
  have hQuotientMem : a * (P.map (comparisonFactor O (c none) a₀ b)).prod / (Q.map (comparisonFactor O (c none) a₀ b)).prod ∈
      K₀ := by
    rw [hProductSqBound]
    exact div_mem (mul_mem haMemBase (prod_mem fun β hβ => pow_mem (hFactorMem5 β hβ) _))
      (prod_mem fun β hβ => pow_mem (hFactorMem5 β hβ) _)
  have hAlgBound : AlgOfSize2 (G^[8] g) E.y
      (a * (P.map (comparisonFactor O (c none) a₀ b)).prod / (Q.map (comparisonFactor O (c none) a₀ b)).prod) := by
    rw [hProductSqBound]
    refine alg_of_size_mul_zpow_prod hG hResult2 (i := 7) (by norm_num) a _ R n (algOfSize_iterate_mono2 (i := 1) hG has_transfer (by norm_num))
      (algOfSize_iterate_mono2 hG h1 (by norm_num)) (fun β hβ => ⟨?_, comparison_factor_ne_zero hNonneg6 β⟩) hFactorBounds.1 hn
    unfold comparisonFactor
    split_ifs
    · exact algOfSize_iterate_mono2 hG (hSubAlgBound β hβ) (by norm_num)
    · exact hbs
  rw [hf']
  refine growth_bound_of_comparison_quotient strict D' hNonneg6 ha0 hDPrimeX (fun β hβ => hxa β (hRootsMemBase β (hPR β hβ))) hApproxDist
    (fun β hβ => hDPrimeBound2 _ (div_mem (sub_mem haZeroMemBase (hRootsMemBase β (hPR β hβ))) hKAux)
      (algOfSize_div hG hA (algOfSize_iterate_mono2 hG (hSubAlgBound β (hPR β hβ)) (by norm_num)) hbs)) ?_ ?_
    (hDPrimeBound2 _ hQuotientMem (algOfSize_iterate_mono2 hG hAlgBound (by norm_num)))
  · intro β hβ heq
    rcases hValCases with hvb | ⟨rfl, hnone⟩
    · rw [map_div₀, heq, hvb, div_self hValOne]
    · exact absurd heq (hnone _ (sub_mem haZeroMemBase (hRootsMemBase β (hPR β hβ)))
        (algOfSize_iterate_mono2 hG (hSubAlgBound β (hPR β hβ)) (by norm_num)))
  · rcases hValCases with hvb | ⟨rfl, hnone⟩
    · have hWitness : O.valuation (a * (P.map (c none - ·)).prod / (Q.map (c none - ·)).prod) =
          O.valuation (a * (P.map (comparisonFactor O (c none) a₀ b)).prod /
            (Q.map (comparisonFactor O (c none) a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuation_prod_eq_comparison_prod hvb _ hLogBound, valuation_prod_eq_comparison_prod hvb _ hnLeQ2]
      exact fun h => hWitness ▸ h
    · intro hv1
      obtain ⟨m₁, hm₁, hn₁⟩ := valuation_prod_sub_factor P hLogBound
      obtain ⟨m₂, hm₂, hn₂⟩ := valuation_prod_sub_factor Q hnLeQ2
      have hW3 : O.valuation (Q.map (comparisonFactor O (c none) a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨β, -, hAtZero⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact comparison_factor_ne_zero one_ne_zero β hAtZero
      have hsAux : AlgOfSize2 (G^[4] g) E.y
          (a * (P.map (comparisonFactor O (c none) a₀ 1)).prod / (Q.map (comparisonFactor O (c none) a₀ 1)).prod) := by
        rw [hProductSqBound]
        refine alg_of_size_mul_zpow_prod hG hResult2 (i := 3) le_rfl a _ R n (algOfSize_iterate_mono2 (i := 1) hG has_transfer (by norm_num))
          (algOfSize_iterate_mono2 hG h1 (by norm_num)) (fun β hβ => ⟨?_, comparison_factor_ne_zero one_ne_zero β⟩) hFactorBounds.1 hn
        unfold comparisonFactor
        split_ifs
        · exact hSubAlgBound β hβ
        · exact algOfSize_iterate_mono2 hG h1 (by norm_num)
      refine eq_one_of_pow_relation (B := G^[2] g) hValOne (hm₁.trans hCardFormula) (hm₂.trans hIndexCard) ?_
        fun k hk hCancels3 => pow_ne_valuation_of_no_small_value hG hA hRoot O K₀ hτ h0 h1 hQuotientMem hsAux hnone k hk hCancels3
      rw [map_div₀, map_mul, hn₁, hn₂, div_eq_one_iff_eq (mul_ne_zero hW3 (pow_ne_zero _ hValOne))] at hv1
      rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff hW3, mul_assoc, hv1, mul_comm]

end ArithmeticCore.V.Main7.HeightTransfer2
