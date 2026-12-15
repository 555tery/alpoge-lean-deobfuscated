/- Reading edition
Combines coefficient bounds for products, derivatives and evaluation in an extra variable
with field hypotheses to obtain a conditional model construction.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements
public import P.Vojta.B.BoundedModelFromDifferentialData
public import P.Arithmetic.S.SmallPolynomialClosure

public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open MvPolynomial ArithmeticCore.V.Derivations2
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5 small_poly_closure coeff_l1_norm_sum_le coeff_l1_norm_prod_le coeff_l1_norm_mul_le
  coeff_l1_norm_monomial total_degree_monomial_le2)
open Fintype (card)

private theorem sq_add_two_le_apply2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem six_mul_le_add_two_sq (b : ℕ) : 6 * b ≤ (b + 2) ^ 2 := by
  rcases Nat.lt_or_ge b 2 with h | h <;> nlinarith

private theorem mul_add_three_mul_add_three_le_sq {a b s : ℕ} (ha : a ≤ b) (hs : s ≤ b) :
    a * s + 3 * a + 3 ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem one_add_succ_mul_le_add_two_sq {s n g : ℕ} (hs : s ≤ g) (hn : n ≤ g) :
    1 + (s + 1) * n ≤ (g + 2) ^ 2 := by
  nlinarith

private theorem self_add_mul_le_add_two_sq {a b : ℕ} (h : a ≤ b) : b + a * b ≤ (b + 2) ^ 2 := by
  nlinarith

private theorem exists_iterate_chain_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    ∃ L : ℕ → ℕ, L 0 = g ∧ (∀ k, L (k + 1) = G (L k)) ∧ Monotone L ∧ L 10 ≤ G' g := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b => by
    have := sq_add_two_le_apply2 h.1 b
    simp only [id]
    nlinarith
  refine ⟨fun k => G^[k] g, rfl, fun k => Function.iterate_succ_apply' G k g,
    fun i j hij => Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility hij g, ?_⟩
  exact (Function.monotone_iterate_of_id_le auxiliaryBlockCompatibility (by norm_num : 10 ≤ 99) g).trans (h.2 g)

private theorem bounded_mono66 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P)
    (hab : a ≤ b) : Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right two_pos hab)⟩

private theorem univariateCoefficientBound_mono4 {σ : Type} {a b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound a q) (hab : a ≤ b) : UnivariateCoefficientBound b q :=
  ⟨h.1.trans hab, fun k => bounded_mono66 (h.2 k) hab⟩

private theorem algOfSize_mono25 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ}
    (h : AlgOfSize2 a y x) (hab : a ≤ b) : AlgOfSize2 b y x :=
  let ⟨H, h0, hH, hx⟩ := h
  ⟨H, h0, bounded_mono66 hH hab, hx⟩

private theorem Sized2.mono {g g' : ℕ} {X : DerivationFrame} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (h : Sized2 g X y c w)
    (hg : g ≤ g') : Sized2 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => algOfSize_mono25 (h.size.1 j) hg,
    fun l => algOfSize_mono25 (h.size.2.1 l) hg, fun i => algOfSize_mono25 (h.size.2.2 i) hg⟩

private theorem bounded_zero {σ : Type} (b : ℕ) : Bounded2 b (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem bounded_C {σ : Type} {b : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ b) :
    Bounded2 b (C m : MvPolynomial σ ℤ) := by
  change Small2 2 b _
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, coeff_l1_norm_monomial]
  exact h

private theorem bounded_one {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  have h := bounded_C (σ := σ) (b := b) (m := 1) (by simpa using Nat.one_le_two_pow)
  rwa [map_one] at h

private theorem bounded_prod7 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) {b : ℕ}
    (h : ∀ i ∈ s, Bounded2 b (f i)) : Bounded2 (s.card * b) (∏ i ∈ s, f i) := by
  change Small2 2 _ _
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (coeff_l1_norm_prod_le _ _).trans ?_⟩
  · exact (Finset.sum_le_card_nsmul _ _ _ fun i hi => (h i hi).1).trans_eq (smul_eq_mul _ _)
  · calc ∏ i ∈ s, coeffNatAbsSum5 (f i) ≤ ∏ _i ∈ s, 2 ^ b := Finset.prod_le_prod fun i hi => (h i hi).2
      _ = 2 ^ (s.card * b) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

private theorem univariate_bound_mul_C {σ : Type} {a b : ℕ} {p : Polynomial (MvPolynomial σ ℤ)}
    {r : MvPolynomial σ ℤ} (hp : UnivariateCoefficientBound a p) (hr : Bounded2 b r) :
    UnivariateCoefficientBound (a + b) (p * Polynomial.C r) :=
  ⟨(Polynomial.natDegree_mul_C_le _ _).trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_mul_C]
    exact (small_poly_closure σ 2 a b _ _ le_rfl).2.2.2.1 (hp.2 k) hr⟩

private theorem univariateCoefficientBound_C {σ : Type} {b : ℕ} {r : MvPolynomial σ ℤ} (hr : Bounded2 b r) :
    UnivariateCoefficientBound b (Polynomial.C r) :=
  ⟨by simp, fun k => by
    rw [Polynomial.coeff_C]
    split_ifs
    exacts [hr, bounded_zero b]⟩

private theorem coeff_bound_of_univariate_bound {σ : Type} {b : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound b q) : UnivariateCoefficientBound (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := h.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases h0 : q.coeff (n + 1) = 0
  · rw [h0, zero_mul]
    exact bounded_zero _
  · have hn : n + 1 ≤ b := (Polynomial.le_natDegree_of_ne_zero h0).trans h.1
    have hc : ((n : MvPolynomial σ ℤ) + 1) = C ((n + 1 : ℕ) : ℤ) := by simp
    rw [hc, two_mul]
    exact (small_poly_closure σ 2 b b _ _ le_rfl).2.2.2.1 (h.2 (n + 1))
      (bounded_C ((Int.natAbs_natCast _).trans_le (hn.trans Nat.lt_two_pow_self.le)))

private theorem eval_split_eq_aeval_extra_variable {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalCoeffPoly c x Θ a = aeval (fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x))
      (a.eval₂ (rename some).toRingHom (X none)) := by
  set v := fun o : Option (γ ⊕ ι) => o.elim Θ (Sum.elim c x)
  have h := Polynomial.hom_eval₂ a (rename some).toRingHom (aeval v).toRingHom (X none)
  have hc : (aeval v).toRingHom.comp (rename some).toRingHom = evaluationHom2 c x := by
    ext i <;> simp [evaluationHom2, v]
  rw [hc] at h
  simpa [evalCoeffPoly, v] using h.symm

private theorem bounded_eval_extra_variable {σ : Type} {b : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound b a) :
    Bounded2 (3 * b) (a.eval₂ (rename some).toRingHom (X none : MvPolynomial (Option σ) ℤ)) := by
  have hX : ∀ i : σ, Small2 2 1 (X (some i) : MvPolynomial (Option σ) ℤ) := fun i =>
    ⟨by simp [totalDegree_X], by rw [X, coeff_l1_norm_monomial]; norm_num⟩
  have hPointwise : ∀ k ∈ a.support,
      ((rename some).toRingHom (a.coeff k) * X none ^ k).totalDegree ≤ 3 * b ∧
        coeffNatAbsSum5 ((rename some).toRingHom (a.coeff k) * X none ^ k) ≤ 2 ^ (2 * b) := by
    intro k hk
    have hk : k ≤ b := (Polynomial.le_natDegree_of_mem_supp k hk).trans h.1
    have hr : Small2 2 (b + b * 1) (rename some (a.coeff k)) := by
      rw [← aeval_X_left_apply (rename some (a.coeff k)), aeval_rename]
      exact (small_poly_closure σ 2 b 1 (a.coeff k) (a.coeff k) le_rfl).2.2.2.2.2 _ _ (h.2 k) hX
    rw [X_pow_eq_monomial]
    refine ⟨(totalDegree_mul _ _).trans ?_, (coeff_l1_norm_mul_le _ _).trans ?_⟩
    · have hm := total_degree_monomial_le2 (Finsupp.single (none : Option σ) k) (1 : ℤ)
      rw [Finsupp.sum_single_index rfl] at hm
      exact (Nat.add_le_add hr.1 hm).trans (by omega)
    · rw [coeff_l1_norm_monomial]
      simpa [two_mul] using hr.2
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  change Small2 2 _ _
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => (hPointwise k hk).1),
    (coeff_l1_norm_sum_le _ _).trans ?_⟩
  have hcard : a.support.card ≤ 2 ^ b := by
    refine (Finset.card_le_card Polynomial.supp_subset_range_natDegree_succ).trans ?_
    rw [Finset.card_range]
    have := h.1
    have := Nat.lt_two_pow_self (n := b)
    omega
  calc ∑ k ∈ a.support, coeffNatAbsSum5 ((rename some).toRingHom (a.coeff k) * X none ^ k)
      ≤ ∑ _k ∈ a.support, 2 ^ (2 * b) := Finset.sum_le_sum fun k hk => (hPointwise k hk).2
    _ = a.support.card * 2 ^ (2 * b) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ b * 2 ^ (2 * b) := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (3 * b) := by rw [← pow_add]; ring_nf

private theorem algOfSize_aeval2 {G : ℕ → ℕ} (hR : Size2.QuotientClosure G) (E : IndependentParameterField) {ι : Type}
    {b : ℕ} {w : ι → E.K} (hw : ∀ l, AlgOfSize2 b E.y (w l)) {P : MvPolynomial ι ℤ}
    (hP : Bounded2 b P) : AlgOfSize2 (G b) E.y (aeval w P) :=
  (hR E b ι).1 w _ hw ⟨P, 1, hP, bounded_one b, by simp, by simp⟩

theorem model_construction_of_field_estimates : FieldModelConstructionStatement := by
  intro free cover identities tree G G' hlift additionLawsExistIff deriv generator exchange g X τ γ ι _ _ _ y c w
    hX hs B _ ξ hB hXiSize hξ
  classical
  obtain ⟨hAlgSizeOf, hResult2, -⟩ := additionLawsExistIff
  obtain ⟨L, hLBound, hLAux2, hMonoLe, hbLower2⟩ := exists_iterate_chain_of_lift hlift g
  have hsq : ∀ k, (L k + 2) ^ 2 ≤ L (k + 1) := fun k => by
    rw [hLAux2]
    exact sq_add_two_le_apply2 hlift.1 (L k)
  have hsg : X.s ≤ g := by have := hX.card_le; omega
  have hgSpec : ∀ k, g ≤ L k := fun k => hLBound ▸ hMonoLe (Nat.zero_le k)
  let E : IndependentParameterField := { K := X.K, τ := τ, y := y, indep := hX.indep }
  have up : ∀ {k x}, AlgOfSize2 (G (L k)) y x → AlgOfSize2 (L (k + 1)) y x := fun h => by
    rwa [hLAux2]
  have mono : ∀ {i j x}, AlgOfSize2 (L i) y x → i ≤ j → AlgOfSize2 (L j) y x := fun h hij =>
    algOfSize_mono25 h (hMonoLe hij)
  have base : ∀ {k x}, AlgOfSize2 g y x → AlgOfSize2 (L k) y x := fun h => algOfSize_mono25 h (hgSpec _)
  have hAdd2 : ∀ {k a b}, AlgOfSize2 (L k) y a → AlgOfSize2 (L k) y b →
      AlgOfSize2 (L (k + 1)) y (a + b) := fun ha hb => up (hAlgSizeOf E _ _ _ ha hb).1
  have hmul : ∀ {k a b}, AlgOfSize2 (L k) y a → AlgOfSize2 (L k) y b →
      AlgOfSize2 (L (k + 1)) y (a * b) := fun ha hb => up (hAlgSizeOf E _ _ _ ha hb).2.1
  have hinv : ∀ {k a}, AlgOfSize2 (L k) y a → AlgOfSize2 (L (k + 1)) y a⁻¹ :=
    fun ha => up (hAlgSizeOf E _ _ _ ha ha).2.2.2.1
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize2 (L 1) y (m : X.K) := fun m hm => by
    have hT := hX.size.2.2 ⟨0, hs⟩
    have h := (hAlgSizeOf E g _ _ hT hT).2.2.2.2.2 m hm
    rwa [hLAux2, hLBound]
  have hZeroTerm : ∀ {k}, 1 ≤ k → AlgOfSize2 (L k) y (0 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 0 (by simp)) hk
  have hBase4 : ∀ {k}, 1 ≤ k → AlgOfSize2 (L k) y (1 : X.K) := fun hk =>
    mono (by exact_mod_cast hint 1 (by simp [Nat.one_le_two_pow])) hk
  have heval : ∀ {k} {μ : Type} {v : μ → X.K} {P : MvPolynomial μ ℤ},
      (∀ l, AlgOfSize2 (L k) y (v l)) → Bounded2 (L k) P → AlgOfSize2 (L (k + 1)) y (aeval v P) :=
    fun hWitness hP => up (algOfSize_aeval2 hResult2 E hWitness hP)
  have hInd2 : ∀ k, G (L k) = L (k + 1) := fun k => (hLAux2 k).symm
  obtain ⟨B', _, η, root, par, rk, pos, hcard, hentry, hRoot5, hT, hη, hrk, hStep17, hSpecializes⟩ :=
    tree X hs B ξ hξ
  have hSizeBound32 : ∀ β i, AlgOfSize2 g y (η β i) := fun β i => by
    rcases hentry β i with h | ⟨β', i', h⟩ <;> rw [h]
    exacts [hX.size.2.2 i, hXiSize β' i']
  obtain ⟨ϑ, W, hComparisonStep, hFrame, hWAux, hW, hW', hMin2, hgen⟩ := generator g X τ γ ι y c w hX
  rw [← hLBound, hInd2, zero_add] at hComparisonStep hFrame
  have hD : ∀ a β i, AlgOfSize2 (L 2) y (X.D a (η β i)) := by
    intro a β i
    have hc0 : ∀ j, AlgOfSize2 (L 1) y (X.D a (c j)) := fun j => by
      rw [X.vertical a _ (by rw [hX.base]; exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩)]
      exact hZeroTerm le_rfl
    have hT1 : ∀ i, AlgOfSize2 (L 1) y (X.D a (X.T i)) := fun i => by
      rw [X.dual]
      split_ifs
      exacts [hBase4 le_rfl, hZeroTerm le_rfl]
    exact up (deriv (L 1) X τ γ ι y c w (X.D a) (hX.mono (hgSpec 1)) hc0 hT1 _ (base (hSizeBound32 β i)))
  have hlog : ∀ β, AlgOfSize2 (L 5) y (logJacobianDet X.D (η β)) := fun β =>
    up ((hResult2 E (L 4) (Fin X.s)).2 (Matrix.of fun a i => X.D a (η β i) / η β i)
      (by rw [Fintype.card_fin]; exact hsg.trans (hgSpec 4)) fun a i => by
        rw [Matrix.of_apply, div_eq_mul_inv]
        exact hmul (mono (hD a β i) (by norm_num)) (hinv (base (hSizeBound32 β i))))
  have hex : ∀ β, ∃ (P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ) (n m : X.K), Bounded2 (L 1) P ∧
      n ≠ 0 ∧ m ≠ 0 ∧ AlgOfSize2 (L 3) y n ∧ AlgOfSize2 (L 3) y m ∧ (β ≠ root →
        evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) P = 0 ∧
        evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) P) = n ∧
        evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) P) = m ∧
        logJacobianDet X.D (η (par β)) * η (par β) (pos β) * n =
          -(logJacobianDet X.D (η β) * η β (pos β) * m)) := by
    intro β
    by_cases h : β = root
    · exact ⟨0, 1, 1, bounded_zero _, one_ne_zero, one_ne_zero, hBase4 (by norm_num),
        hBase4 (by norm_num), fun h' => absurd h h'⟩
    · obtain ⟨P, hPb, h0, h1, h2, h3⟩ := exchange g X τ γ ι y c w hX (η β) (η (par β)) (pos β)
        (fun i => ⟨hSizeBound32 β i, hSizeBound32 (par β) i⟩) (hη β).1 (hη (par β)).1 (hStep17 β h).2
      rw [← hLBound, hInd2, zero_add] at hPb
      have hRatioBound2 : ∀ l, AlgOfSize2 (L 2) y
          (Sum.elim c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β)) l) := by
        rintro (j | _ | i)
        exacts [base (hX.size.1 j), base (hSizeBound32 _ _), base (hSizeBound32 _ _)]
      have hd : ∀ i, Bounded2 (L 2) (pderiv i P) := fun i => by
        refine bounded_mono66 ((small_poly_closure _ 2 (L 1) (L 1) P P le_rfl).2.2.2.2.1 i hPb) ?_
        have : 6 * L 1 ≤ L 2 := (six_mul_le_add_two_sq _).trans (hsq 1)
        omega
      refine ⟨P, _, _, hPb, h1, h2, ?_, ?_, fun _ => ⟨h0, rfl, rfl, h3⟩⟩ <;>
        rw [eval_pair_eq_aeval_sum_elim] <;> exact heval hRatioBound2 (hd _)
  choose P du localUnit hPb hDifferentialNe hDenomNe3 hDiffBound8 hDenomBound3 hP using hex
  have hDerivAlg4 : AlgOfSize2 (L 3) y (evalCoeffPoly c X.T ϑ (Polynomial.derivative W)) := by
    rw [eval_split_eq_aeval_extra_variable]
    refine heval (fun o => ?_) (bounded_mono66 (bounded_eval_extra_variable (coeff_bound_of_univariate_bound hFrame))
      (by rw [← mul_assoc]; exact (six_mul_le_add_two_sq _).trans (hsq 1)))
    rcases o with _ | j | i
    exacts [mono hComparisonStep (by norm_num), base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨a₀, basisLift, ha₀, ha₀', hsub, haZeroAlg, hBaseSpec7⟩ : ∃ a₀ basisLift : X.K, a₀ ≠ 0 ∧ basisLift ≠ 0 ∧
      a₀ - basisLift = ϑ ∧ AlgOfSize2 (L 2) y a₀ ∧ AlgOfSize2 (L 2) y basisLift := by
    by_cases h : ϑ = 0
    · exact ⟨1, 1, one_ne_zero, one_ne_zero, by rw [h, sub_self], hBase4 (by norm_num),
        hBase4 (by norm_num)⟩
    · refine ⟨ϑ + ϑ, ϑ, ?_, h, by ring, hAdd2 hComparisonStep hComparisonStep, mono hComparisonStep (by norm_num)⟩
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero h
  let E₀ : Finset X.K := (Finset.univ.image fun p : B' × Fin X.s => η p.1 p.2) ∪
    Finset.univ.image (fun β => logJacobianDet X.D (η β)) ∪ Finset.univ.image du ∪
    Finset.univ.image localUnit ∪ {evalCoeffPoly c X.T ϑ (Polynomial.derivative W), a₀, basisLift}
  have hEZero : ∀ x ∈ E₀, x ≠ 0 ∧ AlgOfSize2 (L 5) y x := by
    intro x hx
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((⟨p, rfl⟩ | ⟨β, rfl⟩) | ⟨β, rfl⟩) | ⟨β, rfl⟩) | rfl | rfl | rfl
    exacts [⟨(hη p.1).2.1 p.2, base (hSizeBound32 _ _)⟩, ⟨(hη β).1, hlog β⟩,
      ⟨hDifferentialNe β, mono (hDiffBound8 β) (by norm_num)⟩, ⟨hDenomNe3 β, mono (hDenomBound3 β) (by norm_num)⟩,
      ⟨hW', mono hDerivAlg4 (by norm_num)⟩, ⟨ha₀, mono haZeroAlg (by norm_num)⟩,
      ⟨ha₀', mono hBaseSpec7 (by norm_num)⟩]
  have hCardBound10 : card B' ≤ L 1 := by
    have h0 := hsq 0
    rw [hLBound] at h0
    exact hcard.trans ((one_add_succ_mul_le_add_two_sq hsg hB).trans h0)
  have hCardE4 : E₀.card ≤ L 2 := by
    have h : E₀.card ≤ card B' * X.s + card B' + card B' + card B' + 3 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ Finset.card_le_three)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
        · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
            exact Finset.card_image_le.trans (by simp)
        · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    have hsL : X.s ≤ L 1 := hsg.trans (hgSpec 1)
    have : card B' * X.s + 3 * card B' + 3 ≤ L 2 := (mul_add_three_mul_add_three_le_sq hCardBound10 hsL).trans (hsq 1)
    omega
  let F₀ : Finset X.K := E₀ ∪ E₀.image (·⁻¹)
  have hF₀ : ∀ x ∈ F₀, x ≠ 0 ∧ AlgOfSize2 (L 6) y x ∧ x⁻¹ ∈ F₀ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact ⟨(hEZero x h).1, mono (hEZero x h).2 (by norm_num),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      refine ⟨inv_ne_zero (hEZero z hz).1, hinv (hEZero z hz).2, ?_⟩
      rw [inv_inv]
      exact Finset.mem_union_left _ hz
  have hCardF : F₀.card ≤ L 3 :=
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)).trans (by
      have : 6 * L 2 ≤ L 3 := (six_mul_le_add_two_sq (L 2)).trans (hsq 2)
      omega)
  have hESubF : ∀ x, x ∈ E₀ → x ∈ F₀ := fun x hx => Finset.mem_union_left _ hx
  have hrep : ∀ f : F₀, ∃ q a, Bounded2 (L 7) q ∧ UnivariateCoefficientBound (L 7) a ∧ evaluationHom2 c X.T q ≠ 0 ∧
      evaluationHom2 c X.T q * f.1 = evalCoeffPoly c X.T ϑ a := fun f => by
    rw [← hInd2]
    exact hgen (L 6) (hgSpec 6) f.1 (hF₀ f.1 f.2).2.1
  choose q num hqb hCoeffSpec11 hq hnum using hrep
  have hCardFWeak : F₀.card ≤ L 7 := hCardF.trans (hMonoLe (by norm_num))
  let dl : MvPolynomial (γ ⊕ Fin X.s) ℤ := ∏ f : F₀, q f
  have hdlBounded : Bounded2 (L 8) dl := by
    refine bounded_mono66 (bounded_prod7 _ _ fun f _ => hqb f) ?_
    rw [Finset.card_univ, Fintype.card_coe]
    have : L 7 + F₀.card * L 7 ≤ L 8 := (self_add_mul_le_add_two_sq hCardFWeak).trans (hsq 7)
    omega
  have hIsUnit : evaluationHom2 c X.T dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hq f
  have hMul12 : ∀ p r, evalCoeffPoly c X.T ϑ (p * Polynomial.C r) =
      evalCoeffPoly c X.T ϑ p * evaluationHom2 c X.T r := fun p r => by
    simp only [evalCoeffPoly, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  have hClearDenom : ∀ f : F₀, ∃ p, UnivariateCoefficientBound (L 8) p ∧
      evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    intro f
    refine ⟨num f * Polynomial.C (∏ g ∈ Finset.univ.erase f, q g), univariateCoefficientBound_mono4
      (univariate_bound_mul_C (hCoeffSpec11 f) (bounded_prod7 _ _ fun g _ => hqb g)) ?_, ?_⟩
    · have : (Finset.univ.erase f).card ≤ L 7 := Finset.card_erase_le.trans
        (by rw [Finset.card_univ, Fintype.card_coe]; exact hCardFWeak)
      exact (self_add_mul_le_add_two_sq this).trans (hsq 7)
    · rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f), hMul12, ← hnum,
        map_prod]
      ring
  have hcases : ∀ x ∈ F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹},
      x ∈ F₀ ∨ x = evaluationHom2 c X.T dl ∨ x = (evaluationHom2 c X.T dl)⁻¹ := fun x hx =>
    (Finset.mem_union.1 hx).imp_right fun h =>
      (Finset.mem_insert.1 h).imp_right Finset.mem_singleton.1
  have hDlAlg : AlgOfSize2 (L 9) y (evaluationHom2 c X.T dl) := by
    rw [eval_pair_eq_aeval_sum_elim]
    refine heval (fun l => ?_) hdlBounded
    rcases l with j | i
    exacts [base (hX.size.1 j), base (hX.size.2.2 i)]
  obtain ⟨F, hF0SubF, hDlInvMem, hFieldGen, hF0, hInvAux, hCardEq6⟩ : ∃ F : Finset X.K, (∀ x ∈ F₀, x ∈ F) ∧
      (evaluationHom2 c X.T dl)⁻¹ ∈ F ∧
      (∀ x ∈ F, x ∈ F₀ ∨ x = evaluationHom2 c X.T dl ∨ x = (evaluationHom2 c X.T dl)⁻¹) ∧
      (∀ x ∈ F, x ≠ 0) ∧ (∀ x ∈ F, x⁻¹ ∈ F) ∧ F.card ≤ F₀.card + 2 := by
    refine ⟨F₀ ∪ {evaluationHom2 c X.T dl, (evaluationHom2 c X.T dl)⁻¹}, fun x hx => Finset.mem_union_left _ hx,
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hcases,
      ?_, ?_, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _)⟩
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      exacts [(hF₀ x h).1, hIsUnit, inv_ne_zero hIsUnit]
    · intro x hx
      rcases hcases x hx with h | rfl | rfl
      · exact Finset.mem_union_left _ (hF₀ x h).2.2
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · rw [inv_inv]
        exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hFs : ∀ x ∈ F, AlgOfSize2 (L 10) y x := fun x hx => by
    rcases hFieldGen x hx with h | rfl | rfl
    exacts [mono (hF₀ x h).2.1 (by norm_num), mono hDlAlg (by norm_num), hinv hDlAlg]
  have heAux : ∀ f : F, ∃ p, UnivariateCoefficientBound (L 9) p ∧ evaluationHom2 c X.T dl * f.1 = evalCoeffPoly c X.T ϑ p := by
    intro f
    rcases hFieldGen f.1 f.2 with h | h | h
    · obtain ⟨p, hpb, hp⟩ := hClearDenom ⟨f.1, h⟩
      exact ⟨p, univariateCoefficientBound_mono4 hpb (hMonoLe (by norm_num)), hp⟩
    · refine ⟨Polynomial.C (dl * dl), univariateCoefficientBound_C (bounded_mono66
        ((small_poly_closure _ 2 (L 8) (L 8) dl dl le_rfl).2.2.2.1 hdlBounded hdlBounded) ?_), ?_⟩
      · have : 6 * L 8 ≤ L 9 := (six_mul_le_add_two_sq (L 8)).trans (hsq 8)
        omega
      · rw [h, evalCoeffPoly, Polynomial.eval₂_C, map_mul]
    · refine ⟨Polynomial.C 1, univariateCoefficientBound_C (bounded_one _), ?_⟩
      rw [h, mul_inv_cancel₀ hIsUnit, evalCoeffPoly, Polynomial.eval₂_C, map_one]
  choose el hPolyBound12 heAux using heAux
  have hMemCases2 : ∀ x, ((((∃ p : B' × Fin X.s, η p.1 p.2 = x) ∨ ∃ β, logJacobianDet X.D (η β) = x) ∨
      ∃ β, du β = x) ∨ ∃ β, localUnit β = x) → x ∈ F₀ := by
    intro x hx
    refine hESubF _ ?_
    simp only [E₀, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl hx
  have hEtaMem8 : ∀ β i, η β i ∈ F₀ := fun β i => hMemCases2 _ (Or.inl (Or.inl (Or.inl ⟨(β, i), rfl⟩)))
  have hDInvMem2 : ∀ β, (logJacobianDet X.D (η β))⁻¹ ∈ F₀ := fun β =>
    (hF₀ _ (hMemCases2 _ (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))).2.2
  have hDuInvMem : ∀ β, (du β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMemCases2 _ (Or.inl (Or.inr ⟨β, rfl⟩)))).2.2
  have hLocalInvMem : ∀ β, (localUnit β)⁻¹ ∈ F₀ := fun β => (hF₀ _ (hMemCases2 _ (Or.inr ⟨β, rfl⟩))).2.2
  have hInvMem7 : (evalCoeffPoly c X.T ϑ (Polynomial.derivative W))⁻¹ ∈ F₀ :=
    (hF₀ _ (hESubF _ (by simp [E₀]))).2.2
  have hA0Mem : a₀ ∈ F₀ := hESubF _ (by simp [E₀])
  have hBasisLiftMem : basisLift ∈ F₀ := hESubF _ (by simp [E₀])
  let 𝓜 : ImportedModel γ X.s {x // x ∈ F} B' :=
    { dl := dl
      W := W
      el := el
      mp := fun _ => Polynomial.X
      inv := fun f => ⟨f.1⁻¹, hInvAux f.1 f.2⟩
      fr := fun β i => ⟨η β i, hF0SubF _ (hEtaMem8 β i)⟩
      root := root
      par := par
      rk := rk
      pos := pos
      P := P
      u := fun β => ⟨(du β)⁻¹, hF0SubF _ (hDuInvMem β)⟩
      u' := fun β => ⟨(localUnit β)⁻¹, hF0SubF _ (hLocalInvMem β)⟩
      twistedBlock := fun β => ⟨(logJacobianDet X.D (η β))⁻¹, hF0SubF _ (hDInvMem2 β)⟩
      monic := ⟨hWAux, fun _ => Polynomial.monic_X⟩
      rank_le_s := fun β => (hη β).2.2
      base_eq := hrk
      step := fun β h => ⟨(hStep17 β h).1, fun i hi => Subtype.ext ((hStep17 β h).2 i hi)⟩ }
  let e : {x // x ∈ F} := ⟨_, hF0SubF _ hInvMem7⟩
  have auxiliaryBlockCompatibility : SatisfiesFrameIdentities 𝓜 e c X.T ϑ Subtype.val := by
    refine ⟨inv_mul_cancel₀ hW', fun f => mul_inv_cancel₀ (hF0 f.1 f.2),
      fun i => congrFun hRoot5 i, ?_, ?_⟩
    · change (logJacobianDet X.D (η root))⁻¹ = ∏ i, X.T i
      rw [hRoot5]
      exact inv_eq_of_mul_eq_one_right hT
    · intro β hβ
      obtain ⟨h0, h1, h2, h3⟩ := hP β hβ
      refine ⟨h0, ?_, ?_, inv_mul_eq_neg_of_cross_mul (hη β).1 (hη (par β)).1 (hDifferentialNe β) (hDenomNe3 β) h3⟩
      · change (du β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr none) (P β)) = 1
        rw [h1]
        exact inv_mul_cancel₀ (hDifferentialNe β)
      · change (localUnit β)⁻¹ * evaluationHom2 c (fun o : Option (Fin X.s) => o.elim (η (par β) (pos β)) (η β))
          (pderiv (.inr (some (pos β))) (P β)) = 1
        rw [h2]
        exact inv_mul_cancel₀ (hDenomNe3 β)
  have hCardFun2 : ∀ j, c j ∈ X.κ := fun j => by
    rw [hX.base]
    exact IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hspec : ∀ (S : Type) [CommRing S] (c' : γ → S) (T' : Fin X.s → S) (Θ : S)
      (v' : {x // x ∈ F} → S), VanishesOnIdeal (differenceChartEquations c) c' → IsUnit (evaluationHom2 c' T' 𝓜.dl) →
      evalCoeffPoly c' T' Θ 𝓜.W = 0 → (∀ f, evaluationHom2 c' T' 𝓜.dl * v' f = evalCoeffPoly c' T' Θ (𝓜.el f)) →
      VanishesOnIdeal (differenceChartEquations (frameValues c X.T ϑ Subtype.val)) (frameValues c' T' Θ v') :=
    fun S _ c' T' Θ v' hc' hunit hΘ hv' => cover X.K S γ (Fin X.s) {x // x ∈ F} 𝓜.dl W 𝓜.el c
      X.T ϑ Subtype.val c' T' Θ v' hWAux hMin2 hW heAux
      (free X.K X.κ γ (Fin X.s) c X.T hCardFun2 X.basis.1 S c' T' hc') hunit hΘ hv'
  let haStep : {x // x ∈ F} := ⟨a₀, hF0SubF _ hA0Mem⟩
  let sa' : {x // x ∈ F} := ⟨basisLift, hF0SubF _ hBasisLiftMem⟩
  let hbStep : {x // x ∈ F} := ⟨(evaluationHom2 c X.T dl)⁻¹, hDlInvMem⟩
  have hG' : ∀ {k}, k ≤ 10 → L k ≤ G' g := fun hk => (hMonoLe hk).trans hbLower2
  refine ⟨{x // x ∈ F}, B', inferInstance, inferInstance, 𝓜, ϑ, Subtype.val,
    ⟨?_, bounded_mono66 hdlBounded (hG' (by norm_num)), univariateCoefficientBound_mono4 hFrame (hG' (by norm_num)),
      fun f => univariateCoefficientBound_mono4 (hPolyBound12 f) (hG' (by norm_num)),
      fun β => bounded_mono66 (hPb β) (hG' (by norm_num))⟩,
    algOfSize_mono25 hComparisonStep (hG' (by norm_num)), fun f => algOfSize_mono25 (hFs f.1 f.2) hbLower2,
    ?_, ?_, hIsUnit, hW, heAux, ?_, ?_⟩
  · rw [Fintype.card_coe]
    have := hX.card_le
    have h3 : L 3 ≤ L 9 := hMonoLe (by norm_num)
    have h1 : L 1 ≤ L 9 := hMonoLe (by norm_num)
    have hg : g ≤ L 9 := hgSpec 9
    have : 6 * L 9 ≤ L 10 := (six_mul_le_add_two_sq (L 9)).trans (hsq 9)
    have := hG' (le_refl 10)
    omega
  · intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hS := identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v'
      (hspec S c' T' Θ v' hc' hunit hΘ hv') auxiliaryBlockCompatibility
    exact ⟨⟨⟨_, _, (mul_comm _ _).trans hS.1, hS.1⟩, rfl⟩, hS.2⟩
  · refine ⟨haStep, sa', hbStep, e, ?_⟩
    intro S _ c' T' Θ v' hc' hunit hΘ hv'
    have hPreserved := hspec S c' T' Θ v' hc' hunit hΘ hv'
    have h1 := hPreserved (MvPolynomial.X (Sum.inr (some haStep)) - MvPolynomial.X (Sum.inr (some sa')) -
      MvPolynomial.X (Sum.inr none)) (by
        simp only [differenceChartEquations, RingHom.mem_ker, map_sub, aeval_X, frameValues, Sum.elim_inr,
          Option.elim_some, Option.elim_none]
        exact sub_eq_zero.2 hsub)
    have h2 := hPreserved (MvPolynomial.X (Sum.inr (some hbStep)) *
        rename (Sum.inl : γ ⊕ Fin X.s → (γ ⊕ Fin X.s) ⊕ Option {x // x ∈ F}) 𝓜.dl - 1) (by
      simp only [differenceChartEquations, RingHom.mem_ker, map_sub, map_mul, map_one, aeval_X, aeval_rename,
        frameValues, Sum.elim_inr, Sum.elim_comp_inl, Option.elim_some, ← eval_pair_eq_aeval_sum_elim]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hIsUnit))
    simp only [map_sub, map_mul, map_one, aeval_X, aeval_rename, frameValues, Sum.elim_inr,
      Sum.elim_comp_inl, Option.elim_some, Option.elim_none, ← eval_pair_eq_aeval_sum_elim] at h1 h2
    exact ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2,
      (identities X.K S γ {x // x ∈ F} B' X.s 𝓜 e c X.T ϑ Subtype.val c' T' Θ v' hPreserved auxiliaryBlockCompatibility).1⟩
  · intro β'
    exact inv_mul_cancel₀ (hη β').1
  · intro β
    obtain ⟨β', π, h⟩ := hSpecializes β
    exact ⟨β', π, h⟩

end ArithmeticCore.V.Vojta.Field
