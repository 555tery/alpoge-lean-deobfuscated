/- Reading edition
Collects logarithmic derivative identities for negation, quotients, powers and inverses.
Uses them with growth function bounds to prove the step extending integral derivation
models across a transcendental generator.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.D.DifferentialIntegralityUnderAdjunction

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Main7.HeightTransfer2

private theorem lt_self_apply {G : ℕ → ℕ} (h : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)) (h.2 b)

private theorem iterate_mono8 {G : ℕ → ℕ} (h : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  h.1.monotone_iterate_of_le_map (lt_self_apply h b).le hij

private theorem algOfSize_mono40 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hx⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hx⟩

private theorem algOfSize_zero15 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize2 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem isIntegral_of_le2 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K}
    (h : R ≤ R') {x : K} (hx : IsIntegral R x) : IsIntegral R' x :=
  hx.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl)

private theorem isIntegral_of_mem3 {K : Type} [Field K] [CharZero K] {R : Subalgebra ℚ K} {x : K}
    (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

section Deriv
variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

private theorem logDeriv_mul5 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private theorem logDeriv_zpow {x : K} (hx : x ≠ 0) (n : ℤ) : D (x ^ n) / x ^ n = n * (D x / x) := by
  rw [Derivation.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub_one₀ hx]
  field_simp

private theorem logDeriv_neg (x : K) : D (-x) / -x = D x / x := by
  rw [map_neg, neg_div_neg_eq]

private theorem deriv_div_eq {x y : K} (hy : y ≠ 0) : D (x / y) = x / y * (D x / x - D y / y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem deriv_inv_eq {x : K} (hx : x ≠ 0) : D x⁻¹ = -x⁻¹ * (D x / x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

end Deriv

theorem transcendental_step_extension : TranscendentalStepExtension := by
  classical
  intro G G' hL additionLawsExistIff alg_of_size_finite_card_le2 factor E _ O g γ ι _ c ξ R hQ hFrameCond hStepError hR
  obtain ⟨arithmetic, -⟩ := additionLawsExistIff
  have hGood := hL.1
  have hG : ∀ i ≤ 99, G^[i] g ≤ G' g := fun i hi => (iterate_mono8 hGood hi g).trans (hL.2 g)
  have hsub : ∀ {a b : E.K} {k : ℕ}, AlgOfSize2 k E.y a → AlgOfSize2 k E.y b →
      AlgOfSize2 (G (G k)) E.y (a - b) := fun {a b k} ha hb => by
    rw [sub_eq_add_neg]
    exact (arithmetic E (G k) a (-b) (algOfSize_mono40 (lt_self_apply hGood k).le ha)
      (arithmetic E k b b hb hb).2.2.1).1
  set B : Set E.K := {b | AlgOfSize2 (G g) E.y b ∧ IsAlgebraic (gen (c ∘ some)) b}
  have hFinite6 : B.Finite :=
    (alg_of_size_finite_card_le2 E (G g) (hFrameCond.1.trans (lt_self_apply hGood g).le)).1.subset fun b hb => hb.1
  have hZeroCase4 : (0 : E.K) ∈ B :=
    ⟨algOfSize_zero15 _ (Nat.one_le_of_lt (lt_self_apply hGood g)), isAlgebraic_zero⟩
  obtain ⟨α, hAlphaAux4, hAlphaMin⟩ :=
    Set.exists_min_image B (fun b => O.valuation (c none - b)) hFinite6 ⟨0, hZeroCase4⟩
  have hNonzero : ∀ b, IsAlgebraic (gen (c ∘ some)) b → c none - b ≠ 0 := fun b hb h =>
    hStepError (by rw [sub_eq_zero.mp h]; exact hb)
  have hz : c none - α ≠ 0 := hNonzero α hAlphaAux4.2
  set r : E.K → E.K := fun b =>
    if (b - α) / (c none - α) ∈ O then (b - α) / (c none - α) else (c none - α) / (b - α) with hrDef2
  have hIntegral15 : ∀ b, r b ∈ O := fun b => by
    simp only [hrDef2]
    split_ifs with h
    · exact h
    · simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
  have hunit : ∀ b ∈ B, 1 - r b ≠ 0 ∧ (1 - r b)⁻¹ ∈ O ∧ (c none - b = (c none - α) * (1 - r b) ∨
      (b - α ≠ 0 ∧ c none - b = -(b - α) * (1 - r b))) := by
    intro b hb
    have hNonneg6 := hNonzero b hb.2
    simp only [hrDef2]
    split_ifs with h
    · have e : 1 - (b - α) / (c none - α) = (c none - b) / (c none - α) := by
        field_simp
        ring
      rw [e]
      refine ⟨div_ne_zero hNonneg6 hz, ?_, Or.inl (mul_div_cancel₀ _ hz).symm⟩
      rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hAlphaMin b hb) zero_le
    · have hde : b - α ≠ 0 := fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem)
      have hw : (c none - α) / (b - α) ∈ O := by
        simpa [inv_div] using (O.mem_or_inv_mem ((b - α) / (c none - α))).resolve_left h
      have hlt : O.valuation ((c none - α) / (b - α)) < 1 := by
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hw) fun h1 => h ?_
        rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
      have hWitness := Valuation.map_one_sub_of_lt _ hlt
      refine ⟨fun h0 => by rw [h0, map_zero] at hWitness; exact zero_ne_one hWitness, ?_, Or.inr ⟨hde, ?_⟩⟩
      · rw [← O.valuation_le_one_iff, map_inv₀, hWitness, inv_one]
      · field_simp
        ring
  set S : Set E.K :=
    ({s | s ∈ gen c ∧ AlgOfSize2 g E.y s ∧ s ∈ O} ∪ r '' B) ∪ (fun b => (1 - r b)⁻¹) '' B
  have hSFinite : S.Finite :=
    (((alg_of_size_finite_card_le2 E g hFrameCond.1).1.subset fun s hs => hs.2.1).union (hFinite6.image _)).union (hFinite6.image _)
  have hSubring : ∀ s ∈ S, s ∈ O := by
    rintro s ((⟨-, -, hs⟩ | ⟨b, -, rfl⟩) | ⟨b, hb, rfl⟩)
    · exact hs
    · exact hIntegral15 b
    · exact (hunit b hb).2.1
  obtain ⟨hRData, hIndepAux, -, hConstBound3⟩ := hR
  refine ⟨α, R ⊔ Algebra.adjoin ℚ S, hAlphaAux4.2,
    algOfSize_mono40 (hG 3 (by norm_num))
      (hsub (algOfSize_mono40 (lt_self_apply hGood g).le (hFrameCond.2.2 none)) hAlphaAux4.1),
    hRData.sup (Subalgebra.fg_def.2 ⟨S, hSFinite, rfl⟩), ?_, ?_, ?_⟩
  · let O' : Subalgebra ℚ E.K :=
      { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
    have hle : R ⊔ Algebra.adjoin ℚ S ≤ O' := sup_le (fun x hx => hIndepAux x hx) (Algebra.adjoin_le hSubring)
    exact fun x hx => hle hx
  · exact fun s hs hAtomCount2 hsMem => (le_sup_right : Algebra.adjoin ℚ S ≤ R ⊔ Algebra.adjoin ℚ S)
      (Algebra.subset_adjoin (Or.inl (Or.inl ⟨hs, hAtomCount2, hsMem⟩)))
  intro D hD
  set R' := R ⊔ Algebra.adjoin ℚ S
  obtain ⟨chartExponential, hqz⟩ := hD none
  obtain ⟨hIntegralR, hRLogDivVarpiBound⟩ := hConstBound3 D fun j => hD (some j)
  have hle : R ≤ R' := le_sup_left
  have hSR : ∀ s ∈ S, s ∈ R' := fun s hs =>
    (le_sup_right : Algebra.adjoin ℚ S ≤ R') (Algebra.subset_adjoin hs)
  have hIntegral8 : ∀ q : ℚ, IsIntegral R' (q : E.K) := fun q =>
    isIntegral_of_mem3 (by rw [← eq_ratCast (algebraMap ℚ E.K) q]; exact R'.algebraMap_mem q)
  have isIntPolyFamily : IsIntegral R' (D (c none - α) / (c none - α)) := by
    simp only [Option.elim] at hqz
    rw [hqz, Rat.smul_def, mul_div_cancel_right₀ _ hz]
    exact hIntegral8 chartExponential
  have IsDerivSystem : ∀ b ∈ B, IsIntegral R' (D (b - α) / (b - α)) := fun b hb =>
    isIntegral_of_le2 hle (hRLogDivVarpiBound (b - α) (hb.2.isIntegral.sub hAlphaAux4.2.isIntegral).isAlgebraic
      (algOfSize_mono40 (hG 3 (by norm_num)) (hsub hb.1 hAlphaAux4.1)))
  have hDAux5 : ∀ b ∈ B, IsIntegral R' (D (r b)) := by
    intro b hb
    have hrR : r b ∈ R' := hSR _ (Or.inl (Or.inr ⟨b, hb, rfl⟩))
    have e : D (r b) = r b * (D (b - α) / (b - α) - D (c none - α) / (c none - α)) ∨
        D (r b) = r b * (D (c none - α) / (c none - α) - D (b - α) / (b - α)) := by
      simp only [hrDef2]
      split_ifs with h
      · exact Or.inl (deriv_div_eq D hz)
      · exact Or.inr (deriv_div_eq D fun h0 => h (by rw [h0, zero_div]; exact O.zero_mem))
    rcases e with e | e <;> rw [e]
    · exact (isIntegral_of_mem3 hrR).mul ((IsDerivSystem b hb).sub isIntPolyFamily)
    · exact (isIntegral_of_mem3 hrR).mul (isIntPolyFamily.sub (IsDerivSystem b hb))
  have EmbeddingCompatibility : ∀ b ∈ B, IsIntegral R' (D (1 - r b) / (1 - r b)) := by
    intro b hb
    rw [map_sub, Derivation.map_one_eq_zero, zero_sub, div_eq_mul_inv]
    exact (hDAux5 b hb).neg.mul (isIntegral_of_mem3 (hSR _ (Or.inr ⟨b, hb, rfl⟩)))
  have CoordinateFamily : ∀ b ∈ B, IsIntegral R' (D (c none - b) / (c none - b)) := by
    intro b hb
    obtain ⟨hu0, -, hfac | ⟨hde, hfac⟩⟩ := hunit b hb
    · rw [hfac, logDeriv_mul5 D hz hu0]
      exact isIntPolyFamily.add (EmbeddingCompatibility b hb)
    · rw [hfac, logDeriv_mul5 D (neg_ne_zero.mpr hde) hu0, logDeriv_neg]
      exact (IsDerivSystem b hb).add (EmbeddingCompatibility b hb)
  have key : ∀ f ∈ gen c, AlgOfSize2 g E.y f → IsIntegral R' (D f / f) := by
    intro f hf hFrameEstimate
    by_cases hfNeZero2 : f = 0
    · rw [hfNeZero2, div_zero]
      exact isIntegral_zero
    obtain ⟨a, upperThreshold, n, hfeq, hFew, has_transfer, hFactorDeg, hroots⟩ := factor E g γ c f hFrameCond hf hfNeZero2 hFrameEstimate
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hfNeZero2 (by rw [hfeq, zero_mul])
    have hProdBound : ∀ s ⊆ upperThreshold, (∏ b ∈ s, (c none - b) ^ n b) ≠ 0 ∧
        IsIntegral R' (D (∏ b ∈ s, (c none - b) ^ n b) / ∏ b ∈ s, (c none - b) ^ n b) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.prod_empty, Derivation.map_one_eq_zero, div_one]
        exact ⟨one_ne_zero, isIntegral_zero⟩
      | @insert b s hbs ih =>
        intro hs
        have hbBound : b ∈ B := ⟨hFew.2 b (hs (Finset.mem_insert_self b s)),
          (hroots b (hs (Finset.mem_insert_self b s))).1⟩
        obtain ⟨hP0, hP⟩ := ih ((Finset.subset_insert b s).trans hs)
        have hx0 : (c none - b) ^ n b ≠ 0 := zpow_ne_zero _ (hNonzero b hbBound.2)
        rw [Finset.prod_insert hbs, logDeriv_mul5 D hx0 hP0, logDeriv_zpow D (hNonzero b hbBound.2)]
        refine ⟨mul_ne_zero hx0 hP0, IsIntegral.add (IsIntegral.mul ?_ (CoordinateFamily b hbBound)) hP⟩
        simpa using hIntegral8 (n b)
    obtain ⟨hP0, hP⟩ := hProdBound upperThreshold subset_rfl
    rw [hfeq, logDeriv_mul5 D ha0 hP0]
    exact (isIntegral_of_le2 hle (hRLogDivVarpiBound a hFactorDeg (algOfSize_mono40 (hG 1 (by norm_num)) has_transfer))).add hP
  refine ⟨fun x hx => ?_, key⟩
  have hx' : x ∈ Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
    rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (integral_and_deriv_of_mem_adjoin R' D _ ?_ x hx').2
  rintro s (hs | hs)
  · exact ⟨isIntegral_of_mem3 (hle hs), isIntegral_of_le2 hle (hIntegralR s hs)⟩
  refine ⟨isIntegral_of_mem3 (hSR s hs), ?_⟩
  rcases hs with (⟨hScaled8, hAtomCount2, hsMem⟩ | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩
  · by_cases hs0 : s = 0
    · rw [hs0, map_zero]
      exact isIntegral_zero
    have e : D s = s * (D s / s) := by field_simp
    rw [e]
    exact (isIntegral_of_mem3 (hSR s (Or.inl (Or.inl ⟨hScaled8, hAtomCount2, hsMem⟩)))).mul (key s hScaled8 hAtomCount2)
  · exact hDAux5 b hb
  · rw [deriv_inv_eq D (hunit b hb).1]
    exact (isIntegral_of_mem3 (hSR _ (Or.inr ⟨b, hb, rfl⟩))).neg.mul (EmbeddingCompatibility b hb)

end ArithmeticCore.EffectiveDerivationBounds
