/- Reading edition
Shows that a root of a bounded polynomial specialization lies close to the given
coordinate in the controlled set, using coefficient absolute sums, Hasse derivatives and
derivations killing constants.
-/

module
public import P.Vojta.L.LogDerivApproxAndTransferStatements

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly

open ArithmeticCore.V.Vojta

private def l1Norm5 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private lemma l1Norm_eq_sum_of_support_subset2 {σ : Type} (P : MvPolynomial σ ℤ) {T : Finset (σ →₀ ℕ)}
    (hT : P.support ⊆ T) : l1Norm5 P = ∑ a ∈ T, (P.coeff a).natAbs := by
  unfold l1Norm5
  refine Finset.sum_subset hT fun a _ ha => ?_
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

private lemma l1Norm_add_le5 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1Norm5 (P + Q) ≤ l1Norm5 P + l1Norm5 Q := by
  classical
  rw [l1Norm_eq_sum_of_support_subset2 (P + Q) MvPolynomial.support_add,
    l1Norm_eq_sum_of_support_subset2 P Finset.subset_union_left, l1Norm_eq_sum_of_support_subset2 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private lemma coeffAbsSum_sum_le3 {σ ι : Type} (T : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm5 (∑ i ∈ T, f i) ≤ ∑ i ∈ T, l1Norm5 (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [l1Norm5]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1Norm_add_le5 _ _).trans (Nat.add_le_add_left ih _)

private lemma l1Norm_monomial_le2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    l1Norm5 (MvPolynomial.monomial m c) ≤ c.natAbs := by
  classical
  rw [l1Norm_eq_sum_of_support_subset2 _ MvPolynomial.support_monomial_subset]
  simp

private lemma l1Norm_mul_le5 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    l1Norm5 (P * Q) ≤ l1Norm5 P * l1Norm5 Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (coeffAbsSum_sum_le3 _ _).trans ?_
  rw [l1Norm5, l1Norm5, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeffAbsSum_sum_le3 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  exact (l1Norm_monomial_le2 _ _).trans (Int.natAbs_mul _ _).le

private lemma bounded_mul16 {σ : Type} {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hQ : Bounded2 b Q) : Bounded2 (2 * b) (P * Q) := by
  obtain ⟨hP1, hP2⟩ := hP
  obtain ⟨hQLower, hQBound⟩ := hQ
  refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (by omega), ?_⟩
  have h := l1Norm_mul_le5 P Q
  unfold l1Norm5 at h
  calc _ ≤ _ := h
    _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hQBound
    _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

private lemma univariateBound_optionEquivLeft2 {γ : Type} {g : ℕ} {s : MvPolynomial (Option γ) ℤ}
    (hs : Bounded2 g s) : UnivariateCoefficientBound g (MvPolynomial.optionEquivLeft ℤ γ s) := by
  classical
  obtain ⟨hIndexWeightEq, hnorm⟩ := hs
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · rw [MvPolynomial.natDegree_optionEquivLeft]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hIndexWeightEq
  · exact (MvPolynomial.totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans hIndexWeightEq
  · refine le_trans ?_ hnorm
    set G := (MvPolynomial.optionEquivLeft ℤ γ s).coeff k with hG
    calc ∑ d ∈ G.support, (G.coeff d).natAbs
        = ∑ d ∈ G.support, (s.coeff (d.optionElim k)).natAbs := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hG, MvPolynomial.optionEquivLeft_coeff_coeff]
      _ = ∑ a ∈ G.support.image fun d => d.optionElim k, (s.coeff a).natAbs := by
          rw [Finset.sum_image]
          intro d _ d' _ h
          ext i
          simpa using congrArg (fun e => e (some i)) h
      _ ≤ _ := Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
          rw [hG, MvPolynomial.mem_support_iff, MvPolynomial.optionEquivLeft_coeff_coeff] at hd
          exact MvPolynomial.mem_support_iff.mpr hd)

private lemma univariateBound_mul {γ : Type} {b : ℕ} {s s' : MvPolynomial (Option γ) ℤ}
    (hs : Bounded2 b s) (hs' : Bounded2 b s') :
    UnivariateCoefficientBound (2 * b)
      (MvPolynomial.optionEquivLeft ℤ γ s * MvPolynomial.optionEquivLeft ℤ γ s') := by
  rw [← map_mul]
  exact univariateBound_optionEquivLeft2 (bounded_mul16 hs hs')

private lemma coeff_hasseDeriv_optionEquivLeft {γ : Type} (s : MvPolynomial (Option γ) ℤ) (j : ℕ)
    (α : Option γ →₀ ℕ) :
    ((MvPolynomial.optionEquivLeft ℤ γ).symm
        (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))).coeff α =
      ((α none + j).choose j : ℤ) * s.coeff (α + Finsupp.single none j) := by
  rw [← MvPolynomial.optionEquivLeft_coeff_some_coeff_none, AlgEquiv.apply_symm_apply,
    Polynomial.hasseDeriv_coeff]
  have h : α.some.optionElim (α none + j) = α + Finsupp.single none j := by
    ext o
    cases o <;> simp
  rw [← h, ← MvPolynomial.optionEquivLeft_coeff_coeff, ← map_natCast (MvPolynomial.C (σ := γ)),
    MvPolynomial.coeff_C_mul]

private lemma bounded_hasseDeriv {γ : Type} {b : ℕ} {s : MvPolynomial (Option γ) ℤ} (hs : Bounded2 b s)
    (j : ℕ) : Bounded2 (2 * b) ((MvPolynomial.optionEquivLeft ℤ γ).symm
      (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s))) := by
  classical
  set P := (MvPolynomial.optionEquivLeft ℤ γ).symm
    (Polynomial.hasseDeriv j (MvPolynomial.optionEquivLeft ℤ γ s)) with hP
  obtain ⟨hIndexWeightEq, hnorm⟩ := hs
  have hmem : ∀ α ∈ P.support, α + Finsupp.single none j ∈ s.support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff, hP, coeff_hasseDeriv_optionEquivLeft] at hα
    exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hα)
  have hsum : ∀ α : Option γ →₀ ℕ,
      (α + Finsupp.single none j).sum (fun _ e => e) = (α.sum fun _ e => e) + j := by
    intro α
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  refine ⟨?_, ?_⟩
  · refine Finset.sup_le fun α hα => ?_
    have h := MvPolynomial.le_totalDegree (hmem α hα)
    rw [hsum] at h
    omega
  · have hch : ∀ α ∈ P.support, (α none + j).choose j ≤ 2 ^ b := by
      intro α hα
      have h1 := MvPolynomial.monomial_le_degreeOf none (hmem α hα)
      have h2 := MvPolynomial.degreeOf_le_totalDegree s none
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (by omega))
    calc ∑ α ∈ P.support, (P.coeff α).natAbs
        = ∑ α ∈ P.support,
            (α none + j).choose j * (s.coeff (α + Finsupp.single none j)).natAbs := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [hP, coeff_hasseDeriv_optionEquivLeft, Int.natAbs_mul]
          simp
      _ ≤ ∑ α ∈ P.support, 2 ^ b * (s.coeff (α + Finsupp.single none j)).natAbs :=
          Finset.sum_le_sum fun α hα => Nat.mul_le_mul_right _ (hch α hα)
      _ = 2 ^ b * ∑ a ∈ P.support.image (· + Finsupp.single none j), (s.coeff a).natAbs := by
          rw [← Finset.mul_sum, Finset.sum_image fun _ _ _ _ h => add_right_cancel h]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset (by
          intro a ha
          obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp ha
          exact hmem α hα)).trans hnorm)
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

private lemma aeval_eq_eval_optionEquivLeft {Ω γ : Type} [Field Ω] (y : Option γ → Ω)
    (P : MvPolynomial (Option γ) ℤ) :
    MvPolynomial.aeval y P = ((MvPolynomial.optionEquivLeft ℤ γ P).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval (y none) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

private lemma derivation_aeval_const {Ω γ : Type} [Field Ω] [CharZero Ω]
    (v : Derivation ℚ Ω Ω) (z : γ → Ω) (hz : ∀ k, v (z k) = 0) (r : MvPolynomial γ ℤ) :
    v (MvPolynomial.aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, hz, smul_zero, smul_zero, add_zero]

private lemma derivation_root_eq_zero {Ω : Type} [Field Ω] [CharZero Ω] (v : Derivation ℚ Ω Ω) :
    ∀ (n : ℕ) (p : Polynomial Ω), p.natDegree ≤ n → p ≠ 0 → (∀ k, v (p.coeff k) = 0) →
      ∀ a, p.eval a = 0 → v a = 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp hp0 _ a ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, Polynomial.eval_C] at ha
    rw [Polynomial.eq_C_of_natDegree_le_zero hp, ha, map_zero] at hp0
    exact absurd rfl hp0
  | succ n ih =>
    intro p hp hp0 hWitness a ha
    have key : v (p.eval a) = (Polynomial.derivative p).eval a * v a := by
      rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval, Polynomial.sum_def,
        Polynomial.sum_def, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz_pow, hWitness k, smul_zero, add_zero]
      simp only [smul_eq_mul, nsmul_eq_mul]
      ring
    rw [ha, map_zero] at key
    by_cases hd : (Polynomial.derivative p).eval a = 0
    · have hdNonneg : Polynomial.derivative p ≠ 0 := by
        intro h
        have h0 := Polynomial.derivative_eq_zero.mp h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C] at ha
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ha, map_zero] at hp0
        exact hp0 rfl
      refine ih _ ?_ hdNonneg (fun k => ?_) a hd
      · exact (Polynomial.natDegree_derivative_le p).trans (by omega)
      · rw [Polynomial.coeff_derivative, Derivation.leibniz, hWitness, smul_zero, add_zero]
        simp
    · exact (mul_eq_zero.mp key.symm).resolve_left hd

private lemma controlled_add_smul_iff {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω}
    {n : ℕ} (𝒲 : ValuationCharData O n) (D v : Derivation ℚ Ω Ω) (c z : Ω) (hz : v z = 0) :
    𝒲.ControlledApprox (D + c • v) z ↔ 𝒲.ControlledApprox D z := by
  simp only [ValuationCharData.ControlledApprox, Derivation.add_apply, Derivation.smul_apply, hz, smul_zero, add_zero]

private lemma pred_mul_multiset_prod {Ω : Type} [CommMonoid Ω] (pairConsistencyIndicator : Ω → Prop)
    (hmul : ∀ y y', pairConsistencyIndicator y → pairConsistencyIndicator y' → pairConsistencyIndicator (y * y')) (x : Ω) (f : Ω → Ω) (m : Multiset Ω)
    (hx : pairConsistencyIndicator x) (hm : ∀ a ∈ m, pairConsistencyIndicator (f a)) : pairConsistencyIndicator (x * (m.map f).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using hx
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_left_comm]
    exact hmul _ _ (hm a (by simp)) (ih fun b hb => hm b (by simp [hb]))

private lemma sub_root_mem_H {Ω γ : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValuationCharData O N) (y : Option γ → Ω) {b : ℕ} (s : MvPolynomial (Option γ) ℤ)
    (hs : Bounded2 b s) (hBLe15 : b ≤ N)
    (hRootClosed2 : ∀ (g : Polynomial Ω) (x : Ω), g ≠ 0 → g.natDegree ≤ N →
      (∀ k, g.coeff k = 0 ∨ g.coeff k ∈ 𝒲.H) → g.eval x = 0 → x = 0 ∨ x ∈ 𝒲.H)
    (hH : ∀ P, Bounded2 (2 * b) P → MvPolynomial.aeval y P = 0 ∨ MvPolynomial.aeval y P ∈ 𝒲.H)
    (hs0 : MvPolynomial.aeval y s ≠ 0) (a : Ω)
    (ha : ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0) :
    y none - a ∈ 𝒲.H := by
  have hVal2 := aeval_eq_eval_optionEquivLeft y s
  have hNonzero : (MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hVal2
    exact hs0 hVal2
  have hcoeff : ∀ k, (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)).coeff k = MvPolynomial.aeval y
        ((MvPolynomial.optionEquivLeft ℤ γ).symm
          (Polynomial.hasseDeriv k (MvPolynomial.optionEquivLeft ℤ γ s))) := by
    intro k
    rw [Polynomial.taylor_coeff, Polynomial.hasseDeriv_map, aeval_eq_eval_optionEquivLeft y,
      AlgEquiv.apply_symm_apply]
  rcases hRootClosed2 (Polynomial.taylor (y none) ((MvPolynomial.optionEquivLeft ℤ γ s).map
      (MvPolynomial.aeval (y ∘ some)).toRingHom)) (a - y none)
      (by rwa [Ne, Polynomial.taylor_eq_zero])
      (by
        rw [Polynomial.natDegree_taylor]
        exact Polynomial.natDegree_map_le.trans ((univariateBound_optionEquivLeft2 hs).1.trans hBLe15))
      (fun k => by
        rw [hcoeff]
        exact hH _ (bounded_hasseDeriv hs k))
      (by rw [Polynomial.taylor_eval, sub_add_cancel, ha]) with h | h
  · rw [sub_eq_zero] at h
    rw [h] at ha
    exact absurd (hVal2.trans ha) hs0
  · have hm1 : (-1 : Ω) ∈ 𝒲.H := (𝒲.unit (-1) (by simp)).1
    have h' := (𝒲.mul _ hm1 _ h).1
    rwa [neg_one_mul, neg_sub] at h'

theorem root_separation_assembly : SingleVarElimReduction := by
  intro hNLe hRS Ω γ _ _ _ y v b S hb hvt hvy hS
  classical
  have hNondeg := fun p (hp : p ∈ S ×ˢ S) => hRS Ω γ (y ∘ some) (2 * b)
    (MvPolynomial.optionEquivLeft ℤ γ p.1 * MvPolynomial.optionEquivLeft ℤ γ p.2) (by omega)
    (univariateBound_mul (hS _ (Finset.mem_product.mp hp).1) (hS _ (Finset.mem_product.mp hp).2))
  choose! T hTcard hPairSpec6 hPairBound5 using hNondeg
  refine ⟨(S ×ˢ S).biUnion T, ?_, ?_, ?_⟩
  · calc ((S ×ˢ S).biUnion T).card ≤ ∑ p ∈ S ×ˢ S, (T p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, (2 * b + 1) ^ 19 :=
          Finset.sum_le_sum fun p hp => hTcard p hp
      _ = S.card ^ 2 * (2 * b + 1) ^ 19 := by
          rw [Finset.sum_const, Finset.card_product, smul_eq_mul, sq]
  · intro s hs
    obtain ⟨p, hp, homogeneous_eq_span_variable_pow⟩ := Finset.mem_biUnion.mp hs
    exact hPairSpec6 p hp s homogeneous_eq_span_variable_pow
  · intro O N 𝒲 D hN hH hS'
    have hApproxDist := fun p (hp : p ∈ S ×ˢ S) => hPairBound5 p hp O N 𝒲 D hN
      fun s hs => hS' s (Finset.mem_biUnion.mpr ⟨p, hp, hs⟩)
    obtain ⟨-, hDegBound13, -, hRootClosed2⟩ := hNLe Ω O N 𝒲 D
    have hVanish2 : ∀ r : MvPolynomial γ ℤ, v ((MvPolynomial.aeval (y ∘ some)).toRingHom r) = 0 :=
      fun r => derivation_aeval_const v (y ∘ some) (fun k => hvy k) r
    have hNonzero : ∀ s, MvPolynomial.aeval y s ≠ 0 → (MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom ≠ 0 := fun s hs0 h =>
      hs0 (by rw [aeval_eq_eval_optionEquivLeft y, h, Polynomial.eval_zero])
    have hEvalMap2 : ∀ s, MvPolynomial.aeval y s ≠ 0 → ∀ a, ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 → v a = 0 := fun s hs0 a ha =>
      derivation_root_eq_zero v _ _ le_rfl (hNonzero s hs0)
        (fun k => by rw [Polynomial.coeff_map]; exact hVanish2 _) a ha
    have hdiff : ∀ s ∈ S, ∀ s' ∈ S, MvPolynomial.aeval y s ≠ 0 → MvPolynomial.aeval y s' ≠ 0 →
        ∀ a a', ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 →
        ((MvPolynomial.optionEquivLeft ℤ γ s').map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a' = 0 → 𝒲.ControlledApprox D (a - a') := by
      intro s hs s' hs' h0 hAtZero a a' ha ha'
      have h := hApproxDist (s, s') (Finset.mem_product.mpr ⟨hs, hs'⟩)
      dsimp only at h
      rw [Polynomial.map_mul] at h
      have hmul := mul_ne_zero (hNonzero s h0) (hNonzero s' hAtZero)
      exact h.2 a ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha, zero_mul]))
        a' ((Polynomial.mem_roots hmul).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, ha', mul_zero]))
    have hlc : ∀ s ∈ S, 𝒲.ControlledApprox D ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).leadingCoeff := by
      intro s hs
      have h := hApproxDist (s, s) (Finset.mem_product.mpr ⟨hs, hs⟩)
      dsimp only at h
      rw [Polynomial.map_mul, Polynomial.leadingCoeff_mul, ← sq] at h
      exact hDegBound13 _ 2 two_pos (by omega) h.1
    let R : Finset Ω := (S.filter fun s => MvPolynomial.aeval y s ≠ 0).biUnion fun s =>
      ((MvPolynomial.optionEquivLeft ℤ γ s).map
        (MvPolynomial.aeval (y ∘ some)).toRingHom).roots.toFinset
    have hR : ∀ a ∈ R, ∃ s ∈ S, MvPolynomial.aeval y s ≠ 0 ∧
        ((MvPolynomial.optionEquivLeft ℤ γ s).map
          (MvPolynomial.aeval (y ∘ some)).toRingHom).eval a = 0 := by
      intro a ha
      obtain ⟨s, hs, has_transfer⟩ := Finset.mem_biUnion.mp ha
      rw [Finset.mem_filter] at hs
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at has_transfer
      exact ⟨s, hs.1, hs.2, has_transfer.2⟩
    obtain ⟨c, hc⟩ : ∃ c : Ω, ∀ a ∈ R, 𝒲.ControlledApprox (D + c • v) (y none - a) := by
      rcases R.eq_empty_or_nonempty with hBezout2 | hRStep2
      · exact ⟨0, fun a ha => by simp [hBezout2] at ha⟩
      obtain ⟨a₁, ha₁, hMin2⟩ := R.exists_min_image (fun a => O.valuation (y none - a)) hRStep2
      obtain ⟨s₁, hs₁, hFirstNonneg, hr₁⟩ := hR a₁ ha₁
      have hEvalA2 := hEvalMap2 s₁ hFirstNonneg a₁ hr₁
      have hH₁ := sub_root_mem_H 𝒲 y s₁ (hS s₁ hs₁) (by omega) hRootClosed2 hH hFirstNonneg a₁ hr₁
      set c := (D a₁ + 𝒲.ch (y none - a₁) * (y none - a₁) - D (y none)) / v (y none) with hcEq
      refine ⟨c, fun a ha => ?_⟩
      obtain ⟨s, hs, h0, hr⟩ := hR a ha
      have hva := hEvalMap2 s h0 a hr
      obtain ⟨hFactor35, -⟩ := hNLe Ω O N 𝒲 (D + c • v)
      have hDBound : (D + c • v) (y none - a₁) = 𝒲.ch (y none - a₁) * (y none - a₁) := by
        rw [Derivation.add_apply, Derivation.smul_apply, map_sub, map_sub, hEvalA2,
          smul_eq_mul, sub_zero, hcEq, div_mul_cancel₀ _ hvt]
        ring
      have hn₁ : 𝒲.ControlledApprox (D + c • v) (y none - a₁) := by
        refine Or.inr ⟨hH₁, ?_⟩
        rw [hDBound, mul_div_cancel_right₀ _ (fun h => 𝒲.ne_zero (h ▸ hH₁)), sub_self, map_zero]
        exact zero_lt_one
      have hn₂ : 𝒲.ControlledApprox (D + c • v) (a₁ - a) :=
        (controlled_add_smul_iff 𝒲 D v c _ (by rw [map_sub, hEvalA2, hva, sub_zero])).mpr
          (hdiff s₁ hs₁ s hs hFirstNonneg h0 a₁ a hr₁ hr)
      have h := (hFactor35 _ _ hn₁ hn₂).2.2
      rw [sub_add_sub_cancel] at h
      exact h (sub_root_mem_H 𝒲 y s (hS s hs) (by omega) hRootClosed2 hH h0 a hr) (hMin2 a ha)
    refine ⟨c, fun s hs => ?_⟩
    by_cases h0 : MvPolynomial.aeval y s = 0
    · exact Or.inl h0
    obtain ⟨hFactor35, -⟩ := hNLe Ω O N 𝒲 (D + c • v)
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := (MvPolynomial.optionEquivLeft ℤ γ s).map (MvPolynomial.aeval (y ∘ some)).toRingHom)
      IsAlgClosed.card_roots_eq_natDegree
    rw [aeval_eq_eval_optionEquivLeft y, ← hfac, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    refine pred_mul_multiset_prod _ (fun z z' hz hz' => (hFactor35 z z' hz hz').1) _ _ _ ?_ ?_
    · exact (controlled_add_smul_iff 𝒲 D v c _ (by
        rw [Polynomial.leadingCoeff, Polynomial.coeff_map]
        exact hVanish2 _)).mpr (hlc s hs)
    · intro a ha
      have haReal : a ∈ R := Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hs, h0⟩, Multiset.mem_toFinset.mpr ha⟩
      simpa using hc a haReal

end ArithmeticCore.V.AtlasAssembly
