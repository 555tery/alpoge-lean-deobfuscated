/- Reading edition
Shows divisors inherit splitting and root sets on fibers, then builds a small exceptional
set outside which good points generate orbit closures under the twisted correspondence.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem exists_finset_cover_of_card_bound {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, hDataZ, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => hDataZ hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem divisor_fiber_roots_subset {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : eval2 H x ≠ 0) :
    ((eval2 H x).Splits → (eval2 G x).Splits) ∧ periodPoints2 G x ⊆ periodPoints2 H x := by
  have hd : eval2 G x ∣ eval2 H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold periodPoints2 at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : BoxPolynomialBasics → CurveFiberRootFacts → card_common_zeros_le_of_not_dvd → SupportingConditions → generic_split_fiber_card → GenericCurveDistanceBound → GenericFiberStep := by
  intro bound6 comparison2 c2 hLowerBound6 hC8Le hFrame6 K L _ _ _ _ S thetaChar O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨hTLeH, hProduct3, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, hNonzero⟩ := hD
  have hBoundAt := fun G : L[X][X] => bound6 L S.P.m S.P.m 0 0 G 0
  have eval_smul_of_homogeneous : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (hBoundAt G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (hBoundAt O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (hBoundAt O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have hSwap5 : yDegree (swap O₂) = degreeInX O₂ := (hBoundAt O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.m_ge_three
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨gOneTwo, g₁₁, hFrame1_2⟩ := hFrame6 K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, piece2⟩ := hFrame6 K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, indexPair⟩ := hFrame6 K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨gTwoOne, g₂₂, hFrame2_2⟩ := hFrame6 K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := hC8Le L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := hC8Le L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (hLowerBound6 L S.P.m thetaChar hTLeH hProduct3).2
  obtain ⟨T₂, t₂, z₂⟩ := (hLowerBound6 L S.P.m (swap thetaChar) (by simpa using hTLeH) ((hBoundAt thetaChar).2.2.2.1.1 hProduct3)).2
  obtain ⟨I, hI, scaleFactorAux⟩ := exists_finset_cover_of_card_bound (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z hDataZ => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (hDataZ z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (hDataZ z hz).2
  set Z := X₁ ∪ X₂ ∪ gOneTwo ∪ G₂₁ ∪ G₁₂ ∪ gTwoOne ∪ I with hDataZ
  set polynomialConnectionMatrix := Z.image Prod.snd ∪ B₂ ∪ T₂ with hBDef2
  have hMLePow : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have hCardUnion : polynomialConnectionMatrix.card ≤ S.P.quarticErrorBound := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) gOneTwo
    have a₃ := u (X₁ ∪ X₂ ∪ gOneTwo) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ gOneTwo ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ gOneTwo ∪ G₂₁ ∪ G₁₂) gTwoOne
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ gOneTwo ∪ G₂₁ ∪ G₁₂ ∪ gTwoOne) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : polynomialConnectionMatrix.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.quarticErrorBound = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold Orthogonal2.quarticErrorBound; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨polynomialConnectionMatrix.biUnion (periodPoints2 (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul polynomialConnectionMatrix (periodPoints2 (swap O₁)) S.P.m fun y _ => (comparison2 L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (polynomialConnectionMatrix.biUnion (periodPoints2 (swap O₁))) B₁
    have a₃ := card_union_le (polynomialConnectionMatrix.biUnion (periodPoints2 (swap O₁)) ∪ B₁) T₁
    have a₄ : polynomialConnectionMatrix.card * S.P.m ≤ S.P.quarticErrorBound * S.P.m := Nat.mul_le_mul_right _ hCardUnion
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.quarticErrorBound := Nat.le_add_left _ _
    have a₆ : S.P.quarticErrorBound ≤ S.P.quarticErrorBound * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.quarticErrorBound = 3 * (S.P.quarticErrorBound * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (admissibleSpec_succ_iff thetaChar (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := divisor_fiber_roots_subset d₁ x (z₁ x hx₃)
  have hOrthOn : ∀ y ∈ periodPoints2 O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((comparison2 L _ _ x c₁).2.2 y).1 hy
  have hSwap2 : ∀ y, ∀ x' ∈ periodPoints2 (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← eval_smul_of_homogeneous]; exact ((comparison2 L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ periodPoints2 O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ polynomialConnectionMatrix := fun h => hx₁ y h (((comparison2 L _ _ y c₁').2.2 x).2 (by rw [eval_smul_of_homogeneous]; exact hOrthOn y hy))
    simp only [hBDef2, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have leftOutputKeys : ∀ y ∈ periodPoints2 O₁ x, (periodPoints2 (swap O₂) y).card = degreeInX O₂ ∧ ∀ x' ∈ periodPoints2 (swap O₂) y, SplitsToDepth thetaChar n x' := by
    intro y hy
    obtain ⟨-, hSpanAux, -, hDiffOn2⟩ := (admissibleSpec_succ_iff thetaChar n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, intersectionTerm⟩ := divisor_fiber_roots_subset (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨hSwap5 ▸ f₂ y (off y hy).2.1 (q₃ hSpanAux), fun x' h => hDiffOn2 x' (intersectionTerm h)⟩
  have hMemX2 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨hMemX2, fun y hy => (leftOutputKeys y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (periodPoints2 O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : degreeInX O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (periodPoints2 (swap O₂) y).card by rw [(leftOutputKeys y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (scaleFactorAux _ ⟨fun h => hNonzero ⟨h1, h⟩, hOrthOn y hy, hSwap2 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (periodPoints2 (swap O₂) y).card by
        have := c₂.2.1; rw [(leftOutputKeys y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [hDataZ, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (hOrthOn y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨hFrame1_2 _ (hOrthOn y hy) (o x).1.1.1.1.2 a b, piece2 _ (hOrthOn y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (hSwap2 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨indexPair _ (hSwap2 y x' hx') (o x').1.1.2 a b, hFrame2_2 _ (hSwap2 y x' hx') (o x').1.2 a b⟩⟩, (leftOutputKeys y hy).2 x' hx'⟩⟩

end TwoEmbeddingInterpolation.Resultant3
