/- Reading edition
Builds valuation blocks and sums with bounds and inclusion lemmas, defines gadget
parameters, and combines table and shift gadget constructions to show the core reduction
property holds for suitable constants.
-/

module

public import P.Auxiliary.T.TaggedTensorNetworkConstruction
public import P.Auxiliary.B.BalancedWalkRouting

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

open DecodeBudget

@[reducible] def Val.block2 (lo k : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val :=
  ⟨a, Fin k, fun j => lo + j, fun _ => φ⟩
@[reducible] def Val.sum2 (V V' : Val) : Val := ⟨V.a + V'.a, V.Index7 ⊕ V'.Index7, Sum.elim V.var V'.var,
  Sum.elim (fun t v => V.φ t fun k => v (k.castAdd _)) fun t v => V'.φ t fun k => v (k.natAdd _)⟩
section
variable {V V' V'' : Val} {D D' lo lo' hi hi' k j a : ℕ} {φ : (Fin a → F) → SignType × ℤ}
lemma Val.block_has (h1 : lo ≤ j) (h2 : j < lo + k) : (Val.block2 lo k φ).Has2 j φ :=
  ⟨⟨j - lo, by omega⟩, .refl _, Nat.add_sub_cancel' h1, fun _ => rfl⟩
lemma Val.block_withinBounds (h : ∀ v, |(φ v).2| ≤ D) (h1 : lo' ≤ lo) (h2 : lo + k ≤ hi) : (Val.block2 lo k φ).withinBounds D lo' hi :=
  fun t => ⟨h1.trans (Nat.le_add_right ..), (Nat.add_lt_add_left t.2 lo).trans_le h2, h⟩
lemma Val.le_sum_left : V.Le (V.sum2 V') := fun t => ⟨.inl t, Fin.castAddEmb _, rfl, fun _ => rfl⟩
lemma Val.le_sum_right : V'.Le (V.sum2 V') := fun t => ⟨.inr t, Fin.natAddEmb _, rfl, fun _ => rfl⟩
lemma Val.Has2.mono {κ : Type} {ψ : (κ → F) → SignType × ℤ} (h : V.Has2 j ψ) (h' : V.Le V') : V'.Has2 j ψ := by
  obtain ⟨t, e, ht, hφ⟩ := h
  obtain ⟨t', e', ht', hφ'⟩ := h' t
  exact ⟨t', e.trans e', ht'.trans ht, fun v => (hφ' v).trans (hφ _)⟩
lemma Val.withinBounds.sum2 (h : V.withinBounds D lo hi) (h' : V'.withinBounds D lo hi) : (V.sum2 V').withinBounds D lo hi := by
  rintro (t | t)
  · exact ⟨(h t).1, (h t).2.1, fun v => (h t).2.2 _⟩
  · exact ⟨(h' t).1, (h' t).2.1, fun v => (h' t).2.2 _⟩
lemma Val.withinBounds.mono (h : V.withinBounds D lo hi) (h0 : D ≤ D') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : V.withinBounds D' lo' hi' :=
  fun t => ⟨h1.trans (h t).1, (h t).2.1.trans_le h2, fun v => ((h t).2.2 v).trans (Int.ofNat_le.2 h0)⟩
lemma card_relations : card (@LocalRelation V) = 6561 + card V.Index7 * (4 * 4 ^ V.a) := by
  have hCardSign : card SignType = 3 := rfl
  simp [hCardSign]
end

def gadgetParams (K C C' l : ℕ) : GadgetParams := ⟨C * 2 ^ l / K, K * C * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩

def recursiveStep (a e K n₀ : ℕ) : Prop := ∀ (val2 : Val) (D₁ i₀ l I C C' n M γ bitCount : ℕ), val2.withinBounds D₁ 0 i₀ → 1 ≤ I →
  val2.a + 3 ≤ 2 ^ I → 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l →
  K * (C + C') * n ≤ D₁ → 1 ≤ γ → γ ≤ 2 ^ I → a * I + 1 ≤ M → card (@LocalRelation val2) + a * I < 2 ^ bitCount →
  ∃ (V : Val) (E : (TaggedExpansionIndex (a * I + 1) M γ bitCount l (val2.a + a + 1) ⊕ DyadicOutputIndex (a *
      I + 1) M × BinaryVector l → F) → LaurentPoly),
    V.withinBounds D₁ 0 (i₀ + e * I) ∧ V.a = val2.a + K * n ∧ card V.Index7 ≤ card val2.Index7 + 2 * (e * I) ∧ E 0 = 1 ∧
    (∀ x, norm2 D₁ (E x) ≤ 2 ^ ((a * I + 2) * 2 ^ M * γ * ((val2.a + a + 1) * 2 ^ l + 2 * (K * 2 ^ l * size2 (2 ^ l)))) ∧
      VarsInRange 0 (i₀ + e * I) (E x)) ∧
    (∀ q, 2 ^ (a * I + 1) * γ ≤ 2 ^ l → card (@LocalRelation val2) + a * I + bitCount ≤ q → val2.a + a + 1000 ≤ q → l ≤ q →
      @hasSizeBound V _ ((a * I + 2) * 2 ^ M * γ * (K * 2 ^ l * size2 (2 ^ l) * q ^ 50)) E) ∧
    ∀ (T' T y n₁ σ₁ : ℕ) (ε : BinaryVector T' × BinaryVector l ≃+ BinaryVector T) (Pl : Type) [Fintype Pl] (P :
        ProductExpansionParams) (sideBound : Bool → ℕ),
      1 ≤ y → card Pl ≤ y → n₁ = (val2.a + 3) ^ 2 * y * 2 ^ T' → (val2.a + 3) ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T' →
      2 ^ (a * I) * σ₁ ≤ n₁ → D₁ ≤ P.Frame2.D → P.i₀ = i₀ → P.Frame2.Flat i₀ (i₀ + e * I) P.h →
      P.c + P.Q * (2 ^ (a * I) * n₁) * (4 * (K * 2 ^ l * size2 (2 ^ l)) + 3) + P.Frame2.s ≤ P.h →
      (gadgetParams K C C' l).AdmissibleScale P.h (P.Q * (2 ^ (a * I) * n₁)) P.σ →
      2 * (a * (I + 2) * n₁ + γ * (card Pl * 2 ^ T')) ≤ sideBound false * (2 ^ M * γ) →
      16 * a * 2 ^ (a * I) * n₁ ≤ sideBound true * 2 ^ M →
      ∀ f : (BinaryVector T → Pl → F) → LaurentPoly, @hasTranslationInvariantSize val2 _ _ y f →
        HasTaggedProductExpansion P (e * I) σ₁ (2 ^ (a * I) * n₁) (a * n₁) (2 ^ I)
          (10 ^ 5 + 4 * 2 ^ (a * I + 1) * γ + bitCount + (val2.a + a + 1) * (l + (a * I + 1))) (2 ^ M) sideBound E
          fun x : Pl × BinaryVector T' → LatticeExpression l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2

private lemma one_le_logCube (w : ℕ) : 1 ≤ size2 w := Nat.one_le_pow _ _ (Nat.succ_pos _)

private def HasUniformPermutationGadgets {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (fl : G → Equiv.Perm H)
    (β ld K n₀ : ℕ) : Prop :=
  ∀ D l C C' n : ℕ, 1 ≤ C → K * C ≤ C' → n₀ * (C + C') ^ 3 ≤ n → n ∣ 2 ^ l → K * n ≤ 2 ^ l → K * (C + C') * n ≤ D →
    ∃ (a₁ a₂ : ℕ) (φ₁ : (Fin a₁ → F) → SignType × ℤ) (φ₂ : (Fin a₂ → F) → SignType × ℤ), a₁ + a₂ ≤ K * n ∧
      (∀ v, |(φ₁ v).2| ≤ D) ∧ (∀ v, |(φ₂ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Has2 j φ₁ → V.Has2 j φ₂ →
        @hasSquareGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) ∧
          @hasShiftGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) _ _ _ _ _ fl β ld

private lemma param_sum_le {K C C' b n D : ℕ} (hC : 1 ≤ C) (hK : 1 + b ≤ K) (hD : K * (C + C') * n ≤ D) :
    (C + C' + b) * n ≤ D := by
  refine (Nat.mul_le_mul_right n ?_).trans hD
  calc C + C' + b ≤ (1 + b) * (C + C') := by nlinarith [Nat.zero_le (b * C')]
    _ ≤ K * (C + C') := Nat.mul_le_mul_right _ hK

private lemma mul_le_K_mul {c K C b : ℕ} (hC : 1 ≤ C) (hK : c * (1 + b) ≤ K) : c * (C + b) ≤ K * C :=
  calc c * (C + b) ≤ c * ((1 + b) * C) := Nat.mul_le_mul_left _ (by nlinarith)
    _ ≤ K * C := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hK

private lemma tableBox_of_gadget {sizeParam2 β K C C' n l D j : ℕ} {φ} (h :
    UniformFourVertexRepresentation 4 sizeParam2 C C' β n φ) (hC : 1 ≤ C)
    (h1 : 160 * (1 + β) ≤ K) (h2 : 1000 * (sizeParam2 + 1) ≤ K) (hl : n ∣ 2 ^ l) (hn : K * n ≤ 2 ^ l)
    (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has2 j φ) :
    @hasSquareGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) := by
  have hApplied := h.2 V D j (2 ^ l) 4 hV (param_sum_le hC (by omega) hD) hl
    ((Nat.mul_le_mul_right n (by omega)).trans hn) le_rfl
  have short : 2 ^ l ≤ 2 ^ l * size2 (2 ^ l) := Nat.le_mul_of_pos_right _ (one_le_logCube _)
  refine (hasSquareGadget_of_rows hApplied).mono ?_ (Nat.div_le_div_left (by omega) (by omega)) ?_
    (Nat.div_le_div_left (by omega) (by omega)) ?_
  · calc 1000 * (sizeParam2 * 2 ^ l * size2 (2 ^ l) + 2 ^ l) ≤ 1000 * (sizeParam2 * 2 ^ l * size2 (2 ^ l) +
      2 ^ l * size2 (2 ^ l)) := by omega
      _ = 1000 * (sizeParam2 + 1) * 2 ^ l * size2 (2 ^ l) := by ring
      _ ≤ K * 2 ^ l * size2 (2 ^ l) := by gcongr
  · exact Nat.mul_le_mul_right _ ((mul_comm ..).trans_le (mul_le_K_mul hC (by omega)))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

private lemma shiftBox_of_gadget {k d β ld sizeFactor2 b K C C' n l D j : ℕ} {g : Fin d → BinaryVector k} {φ}
    (h : shiftEncoding g β ld sizeFactor2 C C' b n φ) (hC : 1 ≤ C) (h0 : 0 < sizeFactor2) (h1 : sizeFactor2 ≤
        K) (h2 : 1 + b ≤ K) (hl : n ∣ 2 ^ l)
    (hn : K * n ≤ 2 ^ l) (hD : K * (C + C') * n ≤ D) (V : Val) (hV : V.Has2 j φ) :
    @hasShiftGadget V D j (gadgetParams K C C' l) l (K * 2 ^ l * size2 (2 ^ l)) _ _ _ _ _ (fun i => Equiv.addRight (g i)) β ld := by
  have size : sizeFactor2 * 2 ^ l * size2 (2 ^ l) ≤ K * 2 ^ l * size2 (2 ^ l) := by gcongr
  refine (h.2 V D j l hV (param_sum_le hC h2 hD) hl ((Nat.mul_le_mul_right n h1).trans hn)).mono size
    (Nat.div_le_div_left h1 h0) (Nat.mul_le_mul_right _ ?_) (Nat.div_le_div_left h1 h0) size
  simpa using mul_le_K_mul (c := 1) hC (by omega : 1 * (1 + b) ≤ K)

private lemma exists_translation_gadget_constants (h₁ : DiagonalApproximationHypothesis)
    {k d β ld auxParam2 b sizeFactor2 : ℕ} {g : Fin d → BinaryVector k} (h0 : 0 < sizeFactor2)
    (hr : ∀ C C' n : ℕ, 1 ≤ C → sizeFactor2 * (C + b) ≤ C' → auxParam2 * (C + C') ^ 3 ≤ n →
        ∃ φ, shiftEncoding g β ld sizeFactor2 C C' b n φ) :
    ∃ K n₀, 1 ≤ K ∧ HasUniformPermutationGadgets (fun i => Equiv.addRight (g i)) β ld K n₀ := by
  obtain ⟨width, baseConst, sizeParam2, -, hq⟩ := exists_witness_above_cubic_threshold h₁ 4
  have hb : 1 + b ≤ sizeFactor2 * (1 + b) := Nat.le_mul_of_pos_left _ h0
  obtain ⟨K, hBaseLe, hKappaLe, hWidthLe, hSixteenAddWidthLeK⟩ : ∃ K, 160 * (1 + baseConst) ≤ K ∧
      1000 * (sizeParam2 + 1) ≤ K ∧ sizeFactor2 * (1 + b) ≤ K ∧ 16 + sizeFactor2 ≤ K :=
    ⟨160 * (1 + baseConst) + 1000 * (sizeParam2 + 1) + sizeFactor2 * (1 + b) + (16 + sizeFactor2), by omega, by omega, by omega, by omega⟩
  refine ⟨K, width + auxParam2, by omega, fun D l C C' n hC hC' hn hl hK hD => ?_⟩
  rw [add_mul] at hn
  obtain ⟨φ₁, q⟩ := hq C C' n hC ((mul_le_K_mul hC hBaseLe).trans hC') (by omega)
  obtain ⟨φ₂, r⟩ := hr C C' n hC ((mul_le_K_mul hC hWidthLe).trans hC') (by omega)
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  refine ⟨_, _, φ₁, φ₂, ?_, fun v => (q.1 v).trans (Int.ofNat_le.2 (param_sum_le hC (by omega) hD)),
    fun v => (r.1 v).trans (Int.ofNat_le.2 (param_sum_le hC (by omega) hD)), fun V j v₁ v₂ =>
    ⟨tableBox_of_gadget q hC hBaseLe hKappaLe hl hK hD V v₁, shiftBox_of_gadget r hC h0 (by omega) (by omega) hl hK hD V v₂⟩⟩
  calc 8 * n + 8 + sizeFactor2 * n ≤ (16 + sizeFactor2) * n := by rw [add_mul]; omega
    _ ≤ K * n := Nat.mul_le_mul_right _ hSixteenAddWidthLeK

private lemma exists_val_extension {val2 : Val} {D i₀ a₁ a₂ A : ℕ} (m : ℕ) (hV : val2.withinBounds D 0 i₀)
    {φ₁ : (Fin a₁ → F) → SignType × ℤ} {φ₂ : (Fin a₂ → F) → SignType × ℤ} (hA : a₁ + a₂ ≤ A)
    (h₁ : ∀ v, |(φ₁ v).2| ≤ D) (h₂ : ∀ v, |(φ₂ v).2| ≤ D) :
    ∃ V : Val, V.withinBounds D 0 (i₀ + m) ∧ V.a = val2.a + A ∧ card V.Index7 ≤ card val2.Index7 + 2 * m ∧ val2.Le V ∧
      ∀ j, i₀ ≤ j → j < i₀ + m → V.Has2 j φ₁ ∧ V.Has2 j φ₂ := by
  let pad : Val := ⟨A - (a₁ + a₂), Empty, nofun, nofun⟩
  let new : Val := ((Val.block2 i₀ m φ₁).sum2 (Val.block2 i₀ m φ₂)).sum2 pad
  refine ⟨val2.sum2 new, ?_, ?_, ?_, Val.le_sum_left, fun j l r => ⟨?_, ?_⟩⟩
  · exact (hV.mono le_rfl le_rfl (Nat.le_add_right ..)).sum2
      (((Val.block_withinBounds h₁ zero_le le_rfl).sum2 (Val.block_withinBounds h₂ zero_le le_rfl)).sum2 fun t => t.elim)
  · show val2.a + (a₁ + a₂ + (A - (a₁ + a₂))) = val2.a + A
    omega
  · show card (val2.Index7 ⊕ (Fin m ⊕ Fin m) ⊕ Empty) ≤ _
    simp [two_mul]
  · exact (((Val.block_has l r).mono Val.le_sum_left).mono Val.le_sum_left).mono Val.le_sum_right
  · exact (((Val.block_has l r).mono Val.le_sum_right).mono Val.le_sum_left).mono Val.le_sum_right

private lemma exists_injective_nonzero_code {A : Type} [Fintype A] {bitCount : ℕ} (h : card A < 2 ^ bitCount) :
    ∃ cd : A → Fin bitCount → F, cd.Injective ∧ ∀ k, cd k ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_option_embedding_none_zero (A := A) (K := Fin bitCount) (by simpa using h)
  exact ⟨fun k => c (some k), c.injective.comp (Option.some_injective _),
    fun k e => Option.some_ne_none k (c.injective (e.trans hc.symm))⟩

private lemma reduction_of_gadgets {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] {fl : G → Equiv.Perm H}
    {β ld a e K n₀ : ℕ} (hK : 1 ≤ K) (hT : HasUniformPermutationGadgets fl β ld K n₀) (hc : Core a e fl β ld) :
        recursiveStep a e K n₀ := by
  intro val2 D i₀ l I C C' n M γ bitCount hV hI hα hC hC' hn hl hLAux hD hγ hγ' hM hMAux
  obtain ⟨a₁, a₂, φ₁, φ₂, hA, b₁, b₂, hDecomp5⟩ := hT D l C C' n hC hC' hn hl hLAux hD
  obtain ⟨V, ok, arity, hValExtension, le, hValSpec⟩ := exists_val_extension (e * I) hV hA b₁ b₂
  have n1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hl (by positivity)
  have hDPos : 0 < D := (Nat.mul_pos (Nat.mul_pos hK (by omega)) n1).trans_le hD
  have hs : 2 ^ l ≤ K * 2 ^ l * size2 (2 ^ l) :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (one_le_logCube _))
  obtain ⟨𝓜, kinds, args, hRepr, hArgsSpec⟩ := hc val2 V D i₀ l _ I (gadgetParams K C C' l) hDPos le hV hs hI hα
    fun j l r => hDecomp5 V j (hValSpec j l r).1 (hValSpec j l r).2
  obtain ⟨cd, inj, nz⟩ := exists_injective_nonzero_code (kinds.trans_lt hMAux)
  have em : ∀ k, 𝓜.RelationInput k ↪ Fin (val2.a + a + 1) := fun k =>
    (Function.Embedding.nonempty_of_card_le (by simpa using (args k).trans (Nat.le_succ _))).some
  refine ⟨V, dyadicBlockProduct em cd (a * I + 1) M γ, ok, arity, hValExtension, dyadic_product_zero_eq_one em cd nz,
      dyadic_product_norm_and_support em cd inj (fun k x => ?_) hM,
    fun q h1 h2 h3 h4 => dyadic_product_cost_bound em cd hRepr hM hγ h1 (by omega) h3 h4 ?_ hs, ?_⟩
  · exact ⟨hasSizeBound.norm_from_zero_le (hRepr k) ok fun p => x p.1 p.2, hasSizeBound.f670928 (hRepr k) ok fun p => x p.1 p.2⟩
  · exact (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_right _ hγ).trans h1)
  intro T' T y n₁ σ₁ ε Pl _ P sideBound hOneLeY hPl hn₁ hT' hσ hDBound hi flat hWidthParams hScaleWeightTarget hFlatBound hClassSpec f hf
  refine exists_bounded_tagged_contractions em inj nz (hArgsSpec T' T y n₁ σ₁ ε Pl P hOneLeY hPl hn₁ hT' hσ
      hDBound hi flat (le_trans ?_ hWidthParams) hScaleWeightTarget f hf)
    rfl hγ hγ' hM sideBound (by simpa using hFlatBound) hClassSpec
  have : 2 ^ l + 2 * (K * 2 ^ l * size2 (2 ^ l)) + (gadgetParams K C C' l).m + 3 ≤ 4 * (K * 2 ^ l * size2 (2 ^ l)) + 3 := by
    simp only [gadgetParams]; omega
  gcongr

theorem importedProjectiveLevelBound (h₁ : DiagonalApproximationHypothesis) (h₂ : PermutationApproximationHypothesis) :
    ∃ a e K n₀, 1 ≤ a ∧ 1 ≤ e ∧ 1 ≤ K ∧ recursiveStep a e K n₀ := by
  obtain ⟨K₀, exists_cube_assignment⟩ := exists_shift_encoding h₂
  obtain ⟨ν, k₀, hNuSpec⟩ := normalize_with_positions (iterate2 routing_exists) K₀
  obtain ⟨k, hk, d, g, β, ld, d0, hd, hBetaPos, hBetaBound, auxParam2, b, sizeFactor2, hRatioBound4, hr⟩ := exists_cube_assignment ν k₀
  obtain ⟨a, e, a1, e1, hc⟩ := hNuSpec k hk (Fin d) (fun i => Equiv.addRight (g i)) β ld (by simpa using d0)
    (by simpa using hd) hBetaPos (by simpa using hBetaBound)
  obtain ⟨K, n₀, K1, hT⟩ := exists_translation_gadget_constants h₁ hRatioBound4 hr
  exact ⟨a, e, K, n₀, a1, e1, K1, reduction_of_gadgets K1 hT hc⟩

end
end AuxiliaryTheory.SignedSumProduct
