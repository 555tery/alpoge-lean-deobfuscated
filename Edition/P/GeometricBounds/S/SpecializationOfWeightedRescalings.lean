/- Reading edition
Proves that specialization commutes with weighted rescaling when the scale and its inverse
lie in the domain, and controls the algebraic size of rescaled coordinates.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial NumberField ArithmeticCore.V.Vojta

section Values
variable {K E : Type} [Field K] [Field E] (z : ScaledPoint K E)

private lemma val_of_mem13 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by simp [ScaledPoint.val, h]

private lemma val_zero2 : z.val 0 = 0 := by
  rw [val_of_mem13 z z.A.zero_mem]; exact map_zero z.φ

private lemma val_mul36 {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_of_mem13 z h, val_of_mem13 z h', val_of_mem13 z (z.A.mul_mem h h')]; exact map_mul z.φ ⟨y, h⟩ ⟨y', h'⟩

private lemma val_pow2 {y : K} (h : y ∈ z.A) (k : ℕ) : z.val (y ^ k) = z.val y ^ k := by
  rw [val_of_mem13 z h, val_of_mem13 z (z.A.pow_mem h k)]; exact map_pow z.φ ⟨y, h⟩ k

private lemma val_inv_and_ne_zero5 {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) :
    z.val y⁻¹ = (z.val y)⁻¹ ∧ z.val y ≠ 0 := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by
    rw [← val_mul36 z h h', mul_inv_cancel₀ h0, val_of_mem13 z z.A.one_mem]; exact map_one z.φ
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

private lemma zpow_mem_and_val_zpow {y : K} (h : y ∈ z.A) (h' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) (k : ℤ) :
    y ^ k ∈ z.A ∧ z.val (y ^ k) = z.val y ^ k := by
  obtain ⟨hWitness, -⟩ := val_inv_and_ne_zero5 z h h' h0
  cases k with
  | ofNat k => simpa using ⟨z.A.pow_mem h k, val_pow2 z h k⟩
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, ← hWitness]
    exact ⟨z.A.pow_mem h' _, val_pow2 z h' _⟩

private lemma aeval_mem_and_val_aeval30 {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (z.val ∘ w) P := by
  have hsub : aeval w P = z.A.subtype.toIntAlgHom (aeval (fun i => (⟨w i, hw i⟩ : z.A)) P) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  refine ⟨hsub ▸ Subtype.prop _, ?_⟩
  have hVal2 : z.val ∘ w = fun i => z.φ.toIntAlgHom ⟨w i, hw i⟩ := funext fun i => val_of_mem13 z (hw i)
  rw [hVal2, ← MvPolynomial.comp_aeval_apply, val_of_mem13 z (hsub ▸ Subtype.prop _)]
  exact congrArg z.φ (Subtype.ext (hsub.trans rfl))

end Values

private lemma map_aeval_eq_aeval_comp3 {K L σ : Type} [Field K] [Field L] (ι : K →+* L) (w : σ → K) (P : MvPolynomial σ ℤ) :
    ι (aeval w P) = aeval (ι ∘ w) P :=
  MvPolynomial.comp_aeval_apply w ι.toIntAlgHom P

private lemma algOfSize_mono47 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, (polynomial_bound_properties2 _ Unit g g' H H).1 hg hb, hx⟩


private def DifferentialField.toIndependentParameterField5 {n : ℕ} (X : DifferentialField n) : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }

section Growth
variable {G G' : ℕ → ℕ}

private lemma lt_growth4 (hG : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le ((by omega : b < b + 2).trans_le (Nat.le_self_pow (by omega) _)) (hG.2 b)

private lemma iterate_le_iterate_of_le36 (hG : Good G) {i k b b' : ℕ} (hik : i ≤ k) (hb : b ≤ b') : G^[i] b ≤ G^[k] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
  rw [Function.iterate_add_apply]
  refine hG.1.iterate i (hb.trans ?_)
  clear hik
  induction d with
  | zero => exact le_rfl
  | succ d ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_growth4 hG _).le

private lemma le_lift_of_le_iterate2 (h : Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (hx.trans (iterate_le_iterate_of_le36 h.1 hi le_rfl)).trans (h.2 b)

end Growth

section Bounds
variable {σ : Type}

private lemma bounded_mono206 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ Unit g g' P P).1 h hP

private lemma bounded_C_one (g : ℕ) : Bounded2 g (C 1 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ Unit g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

private lemma bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ Unit 1 1 0 0).2.2.1 i

private lemma bounded_X_pow (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ Unit 1 1 (X i) 0).2.2.2.2.2.2.2.1 (bounded_X i) k

private lemma bounded_mul59 {g g' : ℕ} {P P' : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hP' : Bounded2 g' P') :
    Bounded2 (g + g') (P * P') :=
  (polynomial_bound_properties2 σ Unit g g' P P').2.2.2.2.2.2.1 hP hP'

end Bounds

section GrowthLemmas
variable {G : ℕ → ℕ} {n : ℕ} (X : DifferentialField n)

private lemma alg_of_size_of_aeval_quotient (hR : Size2.QuotientClosure G) {ι : Type} {g : ℕ} (w : ι → X.K)
    (hw : ∀ l, AlgOfSize2 g X.τ (w l)) (P P' : MvPolynomial ι ℤ) (hP : Bounded2 g P) (hP' : Bounded2 g P')
    (h0 : aeval w P' ≠ 0) {y : X.K} (hy : aeval w P' * y = aeval w P) : AlgOfSize2 (G g) X.τ y :=
  (hR X.toIndependentParameterField5 g ι).1 w y hw ⟨P, P', hP, hP', h0, hy⟩

private lemma algOfSize_inv2 (hA : Size2.ArithmeticSizeBounds G) {g : ℕ} {y : X.K} (hy : AlgOfSize2 g X.τ y) :
    AlgOfSize2 (G g) X.τ y⁻¹ :=
  (hA X.toIndependentParameterField5 g y y hy hy).2.2.2.1

private lemma alg_of_size_zpow_mul (hR : Size2.QuotientClosure G) {g : ℕ} {a u : X.K} (ha : AlgOfSize2 g X.τ a)
    (hu : AlgOfSize2 g X.τ u) (ha0 : a ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) :
    AlgOfSize2 (G g) X.τ (a ^ k * u) := by
  have hw : ∀ l, AlgOfSize2 g X.τ (![a, u] l) := by intro l; fin_cases l <;> assumption
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine alg_of_size_of_aeval_quotient X hR ![a, u] hw (MvPolynomial.X 0 ^ k * MvPolynomial.X 1) (C 1)
      (bounded_mono206 (by simp at hk; omega) (bounded_mul59 (bounded_X_pow 0 k) (bounded_X 1))) (bounded_C_one g)
      (by simp) ?_
    simp
  · refine alg_of_size_of_aeval_quotient X hR ![a, u] hw (MvPolynomial.X 1) (MvPolynomial.X 0 ^ k) (bounded_mono206 (by omega) (bounded_X 1))
      (bounded_mono206 (by simp at hk; omega) (bounded_X_pow 0 k)) (by simpa using pow_ne_zero k ha0) ?_
    simp [zpow_neg, zpow_natCast, pow_ne_zero k ha0]

end GrowthLemmas

private lemma scale_inv_mem_and_val {K E : Type} [Field K] [Field E] (Q : System) (z : ScaledPoint K E) {a : K} (ha : a ∈ z.A)
    (ha' : a⁻¹ ∈ z.A) (ha0 : a ≠ 0) {u : Fin Q.N → K} (hu : ∀ i, u i ∈ z.A) (i : Fin Q.N) :
    Q.scale_transfer_props a⁻¹ u i ∈ z.A ∧ z.val (Q.scale_transfer_props a⁻¹ u i) = Q.scale_transfer_props (z.val a)⁻¹ (z.val ∘ u) i := by
  obtain ⟨hm, hWitness⟩ := zpow_mem_and_val_zpow z ha ha' ha0 (-Q.wt i)
  have he : Q.scale_transfer_props a⁻¹ u i = a ^ (-Q.wt i) * u i := by simp [System.scale_transfer_props, inv_zpow']
  rw [he]
  refine ⟨z.A.mul_mem hm (hu i), ?_⟩
  rw [val_mul36 z hm (hu i), hWitness]
  simp [System.scale_transfer_props, inv_zpow']

theorem specialization_bound_of_scaling : LocalScalesFromRootSelection := by
  intro hML G G' hLift2 hSL _ hBReal s
  obtain ⟨hA, hR, -⟩ := hSL
  have hG : Good G := hLift2.1
  refine ⟨G s, (lt_growth4 hG s).le, le_lift_of_le_iterate2 hLift2 (i := 1) le_rfl (by norm_num), ?_⟩
  intro s₂ n m j L Q X F E _ _ _ _ _ z x f p hQ hRInput hSections hs₂ hfNeZero2 hFrameEstimate hgen hForms hp
  have hRealizable2 := hRInput
  obtain ⟨hQs, hSp, hSl, hTenBound⟩ := hRealizable2
  have hxs : ∀ q, AlgOfSize2 s X.τ (x q) := (hTenBound _ (hQ.point X.K x hSl.1).1).1.2
  have hsLeS2 : s ≤ s₂ := by have := lt_growth4 hG s; omega
  have hmem : ∀ {g : ℕ} {k : ℕ} {y : X.K}, g ≤ G^[k] s₂ → k ≤ 99 → AlgOfSize2 g X.τ y → y ∈ z.A :=
    fun hg hk hy => hgen _ (algOfSize_mono47 (le_lift_of_le_iterate2 hLift2 hg hk) hy)
  have hGProperty : G s ≤ G^[1] s₂ := hG.1 hsLeS2
  have hwp : 0 < Q.wt p := by
    by_contra h
    exact hp (by simp [System.pow, h])
  have hPowBound8 : Q.pow x p = x p ^ (Q.W / (Q.wt p).toNat) := by simp [System.pow, hwp]
  have he : Q.W / (Q.wt p).toNat ≤ s₂ := (Nat.div_le_self _ _).trans (by have := hQs.1; omega)
  have hL : L ≤ s₂ := by omega
  have hj : j ≤ s₂ := by omega
  have hsq : (s₂ + 1) ^ 2 ≤ G^[1] s₂ := (Nat.pow_le_pow_left (by omega) 2).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 s₂))
  have hAlgSize5 : ∀ a, AlgOfSize2 s X.τ a → AlgOfSize2 (G' s₂) X.τ (Q.pow x p ^ L * a ^ j * f) := by
    intro a ha
    have hw : ∀ l, AlgOfSize2 ((s₂ + 1) ^ 2) X.τ (![x p, a, f] l) := by
      intro l
      fin_cases l
      · exact algOfSize_mono47 (by nlinarith) (hxs p)
      · exact algOfSize_mono47 (by nlinarith) ha
      · exact algOfSize_mono47 (by nlinarith) hFrameEstimate
    have hb := alg_of_size_of_aeval_quotient X hR ![x p, a, f] hw
      (MvPolynomial.X 0 ^ (Q.W / (Q.wt p).toNat * L) * MvPolynomial.X 1 ^ j * MvPolynomial.X 2) (C 1)
      (bounded_mono206 (by nlinarith) (bounded_mul59 (bounded_mul59 (bounded_X_pow 0 _) (bounded_X_pow 1 j)) (bounded_X 2)))
      (bounded_C_one _) (by simp) (y := Q.pow x p ^ L * a ^ j * f) (by simp [hPowBound8, pow_mul])
    exact algOfSize_mono47 (le_lift_of_le_iterate2 hLift2 (show G ((s₂ + 1) ^ 2) ≤ G^[2] s₂ from hG.1 hsq) (by norm_num)) hb
  have hNonneg6 : ∀ a : X.K, a ≠ 0 → Q.pow x p ^ L * a ^ j * f ≠ 0 := fun a ha0 =>
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ ha0)) hfNeZero2
  have hlog : ∀ (absVal : AbsoluteValue E ℝ) (w : IndexSet E), (∀ y, absVal y ≤ 1 → w.norm y ≤ 1) →
      ∃ a, AlgOfSize2 s X.τ a ∧ Q.RationalPairAbove (z.val ∘ x) absVal (z.val a) ∧
        X.HasBoundedLocalWitness X.HasDivisorialBound z.val w (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro absVal w hw
    obtain ⟨a, r, c, ha0, haMem26, hcs, hcDiv, hc, hbelow, rootData7, hRootProp, hroots⟩ :=
      hBReal s n Q X x ℝ (fun y => absVal (z.val y)) hQ hRInput
    have ham : a ∈ z.A := hmem (k := 0) hsLeS2 (by norm_num) haMem26
    have hInvMem6 : a⁻¹ ∈ z.A := hmem hGProperty (by norm_num) (algOfSize_inv2 X hA haMem26)
    have hValANonzero : z.val a ≠ 0 := (val_inv_and_ne_zero5 z ham hInvMem6 ha0).2
    have hExpFactor : ∀ i, c i ∈ z.A := fun i => hmem (k := 0) hsLeS2 (by norm_num) (hcs.2 i)
    have hcAux13 : ∀ i, (c i)⁻¹ ∈ z.A := fun i => hmem hGProperty (by norm_num) (algOfSize_inv2 X hA (hcs.2 i))
    have hQuotMem : ∀ i, a / c i ∈ z.A := fun i => hmem hGProperty (by norm_num) (hcDiv.2 i)
    have hValEq27 : ∀ i, z.val (a / c i) = z.val a / z.val (c i) := by
      intro i
      have hvc := (val_inv_and_ne_zero5 z (hExpFactor i) (hcAux13 i) (hc i).1).2
      rw [eq_div_iff hvc, ← val_mul36 z (hQuotMem i) (hExpFactor i), div_mul_cancel₀ _ (hc i).1]
    refine ⟨a, haMem26, ⟨hValANonzero, (rootData7.1, z.val ∘ rootData7.2), by rw [hForms]; exact ⟨rootData7, hRootProp, rfl⟩, ?_⟩, hNonneg6 a ha0,
      hAlgSize5 a haMem26, r, fun i => a / c i, ⟨hcDiv.1.trans (le_lift_of_le_iterate2 hLift2 hGProperty (by norm_num)),
        fun i => algOfSize_mono47 (le_lift_of_le_iterate2 hLift2 hGProperty (by norm_num)) (hcDiv.2 i)⟩, ?_,
      (hSections p a ha0 hp (algOfSize_mono47 (lt_growth4 hG s).le haMem26)).1 r (fun i => a / c i) hcDiv hbelow⟩
    · intro q hq
      rcases hroots q hq with h0 | ⟨a', hRoot9, haSpec10, hLiftEq6⟩
      · simp only [Function.comp_apply, h0, val_zero2, map_zero]
        exact AbsoluteValue.nonneg _ _
      · have hPrimeMem3 : a' ∈ z.A := hmem (k := 0) hsLeS2 (by norm_num) hRoot9
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hQ.weights.2.2 q hq).le
        rw [hk] at haSpec10 ⊢
        show absVal (z.val (rootData7.2 q)) ≤ _
        rw [← haSpec10, zpow_natCast, zpow_natCast, val_pow2 z hPrimeMem3, map_pow, map_pow]
        exact pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) hLiftEq6 _
    · intro i
      apply hw
      rw [hValEq27 i, map_div₀]
      exact div_le_one_of_le₀ (hc i).2 (AbsoluteValue.nonneg _ _)
  have hreg : ∀ v : FinitePlace E, Q.HasGoodReductionAt4 F (z.val ∘ x) v → ∃ a, AlgOfSize2 s X.τ a ∧
      Q.RationalPairAbove (z.val ∘ x) v.1 (z.val a) ∧ X.HasFinitePlaceModel z F v (G' s₂) m (Q.pow x p ^ L * a ^ j * f) := by
    intro v hWitness
    obtain ⟨augmentedCoords, hValNe, q, hq, hzEq2, hGood⟩ := hWitness
    rw [hForms] at hValNe
    obtain ⟨rootData7, hRootProp, rfl⟩ := hValNe
    obtain ⟨⟨hNBound3, hCoordBound5⟩, hroots⟩ := hTenBound rootData7 hRootProp
    obtain ⟨a, haMem26, hae⟩ := hroots q hq
    have hwq : 0 < Q.wt q := hQ.weights.2.2 q hq
    have hValZero : z.val (rootData7.2 q) ≠ 0 := hzEq2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_zpow _ hwq.ne', eq_comm] at hae
      exact hValZero (by rw [hae, val_zero2])
    have ham : a ∈ z.A := hmem (k := 0) hsLeS2 (by norm_num) haMem26
    have hInvMem6 : a⁻¹ ∈ z.A := hmem hGProperty (by norm_num) (algOfSize_inv2 X hA haMem26)
    have hValANonzero : z.val a ≠ 0 := (val_inv_and_ne_zero5 z ham hInvMem6 ha0).2
    have hCenterMem : ∀ i, rootData7.2 i ∈ z.A := fun i => hmem (k := 0) hsLeS2 (by norm_num) (hCoordBound5 i)
    have hxm : ∀ i, x i ∈ z.A := fun i => hmem (k := 0) hsLeS2 (by norm_num) (hxs i)
    have hEqAux5 : z.val a ^ Q.wt q = z.val (rootData7.2 q) := by
      rw [← (zpow_mem_and_val_zpow z ham hInvMem6 ha0 _).2, hae]
    obtain ⟨hint, ⟨l, hl⟩, hAgreement⟩ := hGood (z.val a) hEqAux5
    have hAtomCount2 : ∀ i, (Q.scale_transfer_props a⁻¹ rootData7.2 i) ∈ z.A ∧ z.val (Q.scale_transfer_props a⁻¹ rootData7.2 i) = Q.scale_transfer_props (z.val a)⁻¹ (z.val ∘ rootData7.2) i :=
      scale_inv_mem_and_val Q z ham hInvMem6 ha0 hCenterMem
    have hsx : ∀ i, (Q.scale_transfer_props a⁻¹ x i) ∈ z.A ∧ z.val (Q.scale_transfer_props a⁻¹ x i) = Q.scale_transfer_props (z.val a)⁻¹ (z.val ∘ x) i :=
      scale_inv_mem_and_val Q z ham hInvMem6 ha0 hxm
    have hvs : z.val ∘ Q.scale_transfer_props a⁻¹ rootData7.2 = Q.scale_transfer_props (z.val a)⁻¹ (z.val ∘ rootData7.2) := funext fun i => (hAtomCount2 i).2
    obtain ⟨hdm, hWeightEq⟩ := aeval_mem_and_val_aeval30 z (Q.scale_transfer_props a⁻¹ rootData7.2) (fun i => (hAtomCount2 i).1) (Q.δ rootData7.1 l)
    rw [hvs] at hWeightEq
    have hdNonneg : aeval (Q.scale_transfer_props a⁻¹ rootData7.2) (Q.δ rootData7.1 l) ≠ 0 := by
      intro h
      have : v (z.val (aeval (Q.scale_transfer_props a⁻¹ rootData7.2) (Q.δ rootData7.1 l))) = 1 := by rw [hWeightEq]; exact hl
      rw [h, val_zero2, map_zero] at this
      exact zero_ne_one this
    have hWs : ∀ i, (Q.wt i).natAbs ≤ s := by
      intro i
      by_cases h : Q.wt i = 0
      · simp [h]
      · have hd : (Q.wt i).natAbs ∣ Q.W := by
          simpa using Int.natAbs_dvd_natAbs.mpr (hQ.weights.2.1 i h)
        exact (Nat.le_of_dvd hQ.weights.1 hd).trans (by have := hQs.1; omega)
    have hScale9 : ∀ (u : Fin Q.N → X.K), (∀ i, AlgOfSize2 s X.τ (u i)) → ∀ i,
        AlgOfSize2 (G (s + 1)) X.τ (Q.scale_transfer_props a⁻¹ u i) := by
      intro u hu i
      have h := alg_of_size_zpow_mul X hR (algOfSize_mono47 (Nat.le_succ s) haMem26) (algOfSize_mono47 (Nat.le_succ s) (hu i))
        ha0 (-Q.wt i) (by simpa using hWs i)
      simpa [System.scale_transfer_props, inv_zpow'] using h
    have hd := alg_of_size_of_aeval_quotient X hR (Q.scale_transfer_props a⁻¹ rootData7.2) (hScale9 _ hCoordBound5) (Q.δ rootData7.1 l) (C 1)
      (bounded_mono206 ((Nat.le_succ s).trans (lt_growth4 hG _).le) ((hQs.2 l).2 rootData7.1).2) (bounded_C_one _) (by simp)
      (y := aeval (Q.scale_transfer_props a⁻¹ rootData7.2) (Q.δ rootData7.1 l)) (by simp)
    have hdi := algOfSize_inv2 X hA hd
    have h1 : s + 1 ≤ G^[1] s₂ := by have := lt_growth4 hG s₂; simp; omega
    have hComp2 : ∀ k ≤ 3, G^[k] (s + 1) ≤ G^[4] s₂ := fun k hk =>
      (iterate_le_iterate_of_le36 hG hk le_rfl).trans (show G^[3] (s + 1) ≤ G^[4] s₂ from hG.1.iterate 3 h1)
    have hdim : (aeval (Q.scale_transfer_props a⁻¹ rootData7.2) (Q.δ rootData7.1 l))⁻¹ ∈ z.A := hmem (hComp2 3 le_rfl) (by norm_num) hdi
    have hGFourth : ∀ k ≤ 3, G^[k] (s + 1) ≤ G' s₂ := fun k hk => le_lift_of_le_iterate2 hLift2 (hComp2 k hk) (by norm_num)
    obtain ⟨Y, ι, x', z', b', hch, hMain, hIotaCoeffNe, hYSpec16⟩ :=
      (hSections p a ha0 hp (algOfSize_mono47 (lt_growth4 hG s).le haMem26)).2 rootData7 hRootProp l hdNonneg
    obtain ⟨hData14, -, -, hIotaX2, hCoordMapEq2, -⟩ := hch
    have hMapEq12 := ((hML n X).1 Y ι hData14).2.2.1
    have hAlgOfSizePull : ∀ {g : ℕ} {y : Y.K} {y' : X.K}, ι y = y' → AlgOfSize2 g X.τ y' → AlgOfSize2 g Y.τ y :=
      fun h hy => (hMapEq12 _ _).1 (h ▸ hy)
    have hIotaX : ∀ i, ι (x' i) = Q.scale_transfer_props a⁻¹ x i := fun i => congrFun hIotaX2 i
    have hIotaZ : ∀ i, ι (z' i) = Q.scale_transfer_props a⁻¹ rootData7.2 i := fun i => congrFun hCoordMapEq2 i
    have hImageEq14 : ι (aeval z' (Q.δ rootData7.1 l))⁻¹ = (aeval (Q.scale_transfer_props a⁻¹ rootData7.2) (Q.δ rootData7.1 l))⁻¹ := by
      rw [map_inv₀, map_aeval_eq_aeval_comp3, hCoordMapEq2]
    have hNG : Q.N + Q.N ≤ G' s₂ := by
      have := hQs.1
      have := hGFourth 0 (by norm_num)
      simp at this
      omega
    refine ⟨a, haMem26, ⟨hValANonzero, (rootData7.1, z.val ∘ rootData7.2), by rw [hForms]; exact ⟨rootData7, hRootProp, rfl⟩, ?_⟩, Y, ι, Q.N + Q.N,
      Fin.append x' z', b', hData14, ⟨hNG, ?_⟩, hMain, ?_, hIotaCoeffNe, ?_, hAlgOfSizePull hIotaCoeffNe (hAlgSize5 a haMem26), Q.N + 1,
      Fin.cons (aeval z' (Q.δ rootData7.1 l))⁻¹ z', ⟨by have := hGFourth 0 (by norm_num); simp at this; omega, ?_⟩, ?_, hYSpec16⟩
    · intro p' _
      have h := hint p'
      change v (Q.scale_transfer_props (z.val a)⁻¹ (z.val ∘ rootData7.2) p') ≤ 1 at h
      change v (z.val (rootData7.2 p')) ≤ v (z.val a ^ Q.wt p')
      have hpos : 0 < v (z.val a ^ Q.wt p') := (AbsoluteValue.pos_iff _).2 (zpow_ne_zero _ hValANonzero)
      simp only [System.scale_transfer_props, Function.comp_apply, inv_zpow', map_mul, zpow_neg, map_inv₀] at h
      rwa [inv_mul_le_iff₀ hpos, mul_one] at h
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hAlgOfSizePull (hIotaX i) (algOfSize_mono47 (hGFourth 1 (by norm_num)) (hScale9 x hxs i))
      · rw [Fin.append_right]
        exact hAlgOfSizePull (hIotaZ i) (algOfSize_mono47 (hGFourth 1 (by norm_num)) (hScale9 rootData7.2 hCoordBound5 i))
    · convert hAgreement using 3
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Function.comp_apply, Fin.append_left, hIotaX, (hsx i).2]
      · simp only [Function.comp_apply, Fin.append_right, hIotaZ, (hAtomCount2 i).2]
    · intro h
      exact hNonneg6 a ha0 (by rw [← hIotaCoeffNe, h, map_zero])
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact hAlgOfSizePull hImageEq14 (algOfSize_mono47 (hGFourth 3 le_rfl) hdi)
      · rw [Fin.cons_succ]
        exact hAlgOfSizePull (hIotaZ i) (algOfSize_mono47 (hGFourth 1 (by norm_num)) (hScale9 rootData7.2 hCoordBound5 i))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ rootData7.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) 0))) ≤ 1
        rw [Fin.cons_zero, hImageEq14, (val_inv_and_ne_zero5 z hdm hdim hdNonneg).1, map_inv₀, hWeightEq, hl, inv_one]
      · change v (z.val (ι ((Fin.cons (aeval z' (Q.δ rootData7.1 l))⁻¹ z' : Fin (Q.N + 1) → Y.K) i.succ))) ≤ 1
        rw [Fin.cons_succ, hIotaZ, (hAtomCount2 i).2]
        exact hint i
  refine ⟨fun v => hlog v.1 (.inl v) ?_, fun v => ⟨hlog v.1 (.inr v) (fun y hy => hy), hreg v⟩⟩
  intro y hy
  exact pow_le_one₀ (AbsoluteValue.nonneg _ _) hy

end ArithmeticCore.MilnorWood2.Cone
