/- Reading edition
Defines graded families of admissible functions and bounded local product expansions, then
develops reindexing, counting, and factor replacement rules for these expansions.
-/

module

public import P.Auxiliary.L.LocalFactorNetworksAndEqualityRouting

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure GradedFunctionFamily where
  W : Type
  [one_le_I_two : Fintype W] [alpha_add_three_le_two_pow_I_two : Zero W]
  FieldInequalityAt : ℕ → ∀ Λ : Type, ((Λ → W) → LaurentPoly) → Prop
  reindex2 : ∀ {i Λ Λ' f}, FieldInequalityAt i Λ f → ∀ r : Λ → Option Λ', FieldInequalityAt i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), FieldInequalityAt i Λ fun a => indicator2 (a j = a k)
  constantLift : ∀ {i Λ} (c : LaurentPoly), c = 0 ∨ c = 1 → FieldInequalityAt i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → FieldInequalityAt i Λ f → FieldInequalityAt i' Λ f
  D : ℕ
  toExponent2 : ℕ
  lw : ℕ
  f670928 : ∀ {i Λ f}, FieldInequalityAt i Λ f → ∀ a, VarsInRange 0 i (f a)
  norm2 : ∀ {i Λ f}, FieldInequalityAt i Λ f → ∀ a, norm2 D (f a) ≤ 2 ^ toExponent2
  card : card W ≤ 2 ^ lw
attribute [instance] GradedFunctionFamily.one_le_I_two GradedFunctionFamily.alpha_add_three_le_two_pow_I_two
abbrev GradedFunctionFamily.at (𝓕 : GradedFunctionFamily) (i : ℕ) : LocalFunctionFamily := ⟨𝓕.W, 𝓕.FieldInequalityAt i,
    𝓕.reindex2, 𝓕.eq, 𝓕.constantLift⟩

structure ExpansionContext where
  𝓕 : GradedFunctionFamily
  ExtraInput : Type
  [fin : Fintype ExtraInput]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : ValueContext (Fin z) z
  P : ProductExpansionParams
  p : GadgetParams
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (ExtraInput → 𝓕.W) → LaurentPoly
attribute [instance] ExpansionContext.hz ExpansionContext.fin
abbrev ExpansionContext.currentFamily (𝒜 : ExpansionContext) : LocalFunctionFamily := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev ExpansionContext.W (𝒜 : ExpansionContext) := 𝒜.𝓕.W
abbrev ExpansionContext.FieldInequalityAt (𝒜 : ExpansionContext) := 𝒜.𝓕.FieldInequalityAt (𝒜.P.i₀ + 𝒜.k)
abbrev ExpansionContext.up (𝒜 : ExpansionContext) (c : ℕ) : ExpansionContext := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev ExpansionContext.next (𝒜 : ExpansionContext) (e : ℕ) : ExpansionContext := { 𝒜 with k := 𝒜.k + e }
def ExpansionContext.withinBounds (𝒜 : ExpansionContext) : Prop := 𝒜.𝓕.D = 𝒜.P.Frame2.D ∧ 𝒜.P.Frame2.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.toExponent2 + 𝒜.p.m + 3) + 𝒜.P.Frame2.s ≤ 𝒜.P.h ∧ 𝒜.p.AdmissibleScale 𝒜.P.h (𝒜.P.Q * 𝒜.nb) 𝒜.P.σ
def Good {R : Type} [Fintype R] (σ₁ : ℕ) (component2 : R → Option (ℕ × Bool)) (κ : R → F) : Prop :=
    ∀ j, left_independent_input_proof component2 κ j ≤ σ₁

variable {𝒜 : ExpansionContext} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ]
  {c c' N N' : ℕ}

def HasLocalProductExpansion (𝒜 : ExpansionContext) (c N : ℕ) (TaggedIndex : (R → F) → Prop) (V : (R → F) →
    (𝒜.ExtraInput → 𝒜.W) → LaurentPoly)
    (shareChannel : (R → F) → (X → Λ → 𝒜.W) → LaurentPoly) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.ExtraInput))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → LaurentPoly), card Λ ≤ 𝒜.Γ.budget c ∧ card C ≤ 𝒜.Γ.budget c ∧
    (∀ v i, IsBudgetDecodable 𝒜.Γ c (st v i)) ∧ (∀ v j, IsBudgetDecodable 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.FieldInequalityAt _ (op v j κ)) ∧
    (∀ κ, TaggedIndex κ → ∑ v, (o097893 (st v · κ ≠ none) + o097893 (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * shareChannel κ a

variable {shareChannel : (R → F) → (X → Λ → 𝒜.W) → LaurentPoly} {TaggedIndex : (R → F) → Prop} {V : (R → F) →
    (𝒜.ExtraInput → 𝒜.W) → LaurentPoly}
lemma HasLocalProductExpansion.mono (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) (hc :
    c ≤ c') (hN : N ≤ N') : HasLocalProductExpansion 𝒜 c' N' TaggedIndex V shareChannel := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (budget_mono hc), h2.trans (budget_mono hc), fun v i => (h3 v i).mono hc,
    fun v i => (h4 v i).mono hc, h5, fun κ hκ => (h6 κ hκ).trans hN, h7⟩
lemma HasLocalProductExpansion.up (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) :
    HasLocalProductExpansion (𝒜.up c) 0 N TaggedIndex V shareChannel := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [ValueContext.up, ValueContext.budget]), h2.trans (by simp [ValueContext.up,
      ValueContext.budget]),
    fun v i => (h3 v i).up, fun v i => (h4 v i).up, h5⟩
lemma HasLocalProductExpansion.congr (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) {channel} (e : ∀ ω a,
    channel ω a = shareChannel ω a) : HasLocalProductExpansion 𝒜 c N TaggedIndex V channel := by
  rwa [funext₂ e]
lemma growth_count_inl_le (component2 : R → Option (ℕ × Bool)) (extendedStep : R' → Option (ℕ × Bool)) (ω : R ⊕ R' → F) (j : ℕ × Bool) :
    left_independent_input_proof component2 (fun r => ω (.inl r)) j ≤ left_independent_input_proof
        (Sum.elim component2 extendedStep) ω j :=
  card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn
lemma Good.restrict_inl {σ₁ : ℕ} {component2 : R → Option (ℕ × Bool)} {extendedStep : R' → Option (ℕ × Bool)} {ω : R ⊕ R' → F}
    (h : Good σ₁ (Sum.elim component2 extendedStep) ω) : Good σ₁ component2 fun r => ω (.inl r) :=
  fun j => (growth_count_inl_le component2 extendedStep ω j).trans (h j)
lemma Good.topPath (σ₁ : ℕ) (component2 : R → Option (ℕ × Bool)) : Good σ₁ component2 0 := fun j => by simp [left_independent_input_proof]

private lemma norm_indicator_product_le {𝓕 : GradedFunctionFamily} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → LaurentPoly) (h : ∀ v j, 𝓕.FieldInequalityAt i _ (op v j)) (a : X → Λ → 𝓕.W) :
    norm2 𝓕.D ((∏ v, indicator2 (t v) * ∏ j, op v j (a v)) * indicator2 q) ≤ 2 ^ (card X * card C * 𝓕.toExponent2) := by
  have node : ∀ v, norm2 𝓕.D (indicator2 (t v) * ∏ j, op v j (a v)) ≤ 2 ^ (card C * 𝓕.toExponent2) := fun v =>
    calc _ ≤ norm2 𝓕.D (indicator2 (t v)) * norm2 𝓕.D (∏ j, op v j (a v)) := norm_mul_le2
      _ ≤ 1 * ∏ j, norm2 𝓕.D (op v j (a v)) :=
        mul_le_mul (norm_indicator_le_one _) (norm_prod_le ..) (normOf_nonneg ..) zero_le_one
      _ ≤ 1 * ∏ _j : C, (2 : ℝ) ^ 𝓕.toExponent2 :=
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => normOf_nonneg ..) fun j _ => 𝓕.norm2 (h v j) _) zero_le_one
      _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]
  calc _ ≤ norm2 𝓕.D (∏ v, indicator2 (t v) * ∏ j, op v j (a v)) * norm2 𝓕.D (indicator2 q) := norm_mul_le2
    _ ≤ (∏ v, norm2 𝓕.D (indicator2 (t v) * ∏ j, op v j (a v))) * 1 :=
      mul_le_mul (norm_prod_le ..) (norm_indicator_le_one _) (normOf_nonneg ..) (prod_nonneg fun _ _ => normOf_nonneg ..)
    _ ≤ (∏ _v : X, (2 : ℝ) ^ (card C * 𝓕.toExponent2)) * 1 :=
      mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => normOf_nonneg ..) fun v _ => node v) zero_le_one
    _ = _ := by rw [mul_one, prod_const, card_univ, ← pow_mul, mul_comm, mul_assoc]

private lemma assignment_card_product_le (𝓕 : GradedFunctionFamily) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, ZMod.card, pow_add, ← pow_mul, mul_comm _ 𝓕.lw,
    pow_mul 2 𝓕.lw, mul_comm (card X)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left 𝓕.card _)

theorem HasLocalProductExpansion.exists_power_series_correction {U B : Type} [Fintype U] [Fintype B] {component2 : R →
    Option (ℕ × Bool)} (ok : 𝒜.withinBounds) (hk : 𝒜.k < 𝒜.km)
    (hR : boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W) → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → TriState → LaurentPoly) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F) → LaurentPoly)
    (hg : ∀ κ a u, IsSplitGadget 𝒜.P.Frame2.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * g' κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.budget c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V fun κ a => indicator2 (q κ a) * ∏ u, indicator2 (I κ a u)) :
    ∃ V', boundedProductExpansion 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim component2 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      HasLocalProductExpansion (𝒜.next 1) c N (Good 𝒜.σ₁ (Sum.elim component2 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => indicator2 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hΛ, hC, one_le_I_one, three_le_two_pow_I_one, hSizeBound, hN, hAuxBound2, hV⟩ := h
  obtain ⟨hD, hF, hc, hAux⟩ := ok
  let M : (R → F) → (𝒜.ExtraInput → 𝒜.W) → (X → Λ → 𝒜.W) → LaurentPoly := fun κ x a =>
    (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * indicator2 (q κ a)
  have hep : ∀ κ x a, VarsInRange 0 (𝒜.P.i₀ + 𝒜.k) (M κ x a) := fun κ x a =>
    (VarsInRange.abelianProd fun v _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun j _ =>
        𝒜.𝓕.f670928 (hSizeBound v j κ) _)).mul (IsSign.indicator2 _).f670928
  have hCardProdLe : card X * card Λ ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hΛ).trans h2
  have hXC : card X * card C ≤ 𝒜.nb := (Nat.mul_le_mul_left _ hC).trans h2
  have hSumMUpper : ∀ x, ∑ κ, ∑ a, norm2 𝒜.P.Frame2.D (M κ x a) ≤ 2 ^ (𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.toExponent2)) := fun x =>
    calc _ ≤ ∑ _κ : R → F, ∑ _a : X → Λ → 𝒜.W, (2 : ℝ) ^ (card X * card C * 𝒜.𝓕.toExponent2) :=
          sum_le_sum fun κ _ => sum_le_sum fun a _ => hD ▸ norm_indicator_product_le _ _ (op · · κ) (hSizeBound · · κ) a
      _ = (card (R → F) * card (X → Λ → 𝒜.W) : ℕ) * 2 ^ (card X * card C * 𝒜.𝓕.toExponent2) := by
          simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ ≤ 2 ^ (card R + card X * card Λ * 𝒜.𝓕.lw) * 2 ^ (card X * card C * 𝒜.𝓕.toExponent2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast assignment_card_product_le 𝒜.𝓕) (by positivity)
      _ ≤ _ := by
          rw [← pow_add, mul_add, mul_add, mul_one]
          exact pow_le_pow_right₀ one_le_two
            (add_le_add (add_le_add h1 (Nat.mul_le_mul_right _ hCardProdLe)) (Nat.mul_le_mul_right _ hXC))
  have hF' : 𝒜.P.Frame2.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.k + 1) 𝒜.P.h := hF.sub2 le_rfl (by omega) (by omega)
  refine ⟨_, hR.exists_power_series_correction hF' M (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hV, M, mul_assoc]) hep hSumMUpper (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) hc) hAux, C, inferInstance, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hΛ, hC, fun v i => CoordPolynomial.comp (one_le_I_one v i) Sum.inl,
    fun v j => CoordPolynomial.comp (three_le_two_pow_I_one v j) Sum.inl, fun v j ω => 𝒜.𝓕.mono (Nat.le_succ _) (hSizeBound ..),
    fun ω hω => hN _ hω.restrict_inl, fun ω => hAuxBound2 _, fun ω x => ?_⟩
  simp only [M, mul_assoc]

lemma count_prod2 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : o097893 p = ∑ a, o097893 fun b => p (a, b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type]
lemma count_sum2 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    o097893 p = o097893 (fun a => p (.inl a)) + o097893 fun b => p (.inr b) := by simp only [count_eq_sum_indicator, Fintype.sum_sum_type]
lemma count_mono2 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : o097893 p ≤ o097893 q :=
  count_le_of_surjective_on id fun a ha => ⟨a, h a ha, rfl⟩

lemma sum_product_of_injective_placement {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W] (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → LaurentPoly) (T' : X × S → (U → W) → LaurentPoly)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = indicator2 (∀ u, w u = d))
    (G : (Y → U → W) → LaurentPoly) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  rw [sum_curry_prod, ← sum_indicator_injective_extend (fun _ => d) _ hi]
  refine sum_congr rfl fun a _ => ?_
  rw [← Fintype.prod_prod_type fun s => T' s (a s), ← mul_assoc, ← prod_boolIndicator,
    Fintype.prod_of_injective pl hi _ (fun s => if ∃ y, pl y = s then T' s (a s) else 1)
      (fun s hs => ite_eq_right hs) fun y => by rw [ite_eq_left ⟨y, rfl⟩, h1], ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun s _ => by split_ifs with h <;> simp [h, h2 s, funext_iff]
lemma sum_le_of_injective_placement {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) → m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_of_injective pl hi _ _ (fun s => h2 _ _) fun _ => rfl]
  exact sum_le_sum fun y _ => h1 y

lemma HasLocalProductExpansion.stageFactor {S : Type} [Fintype S] (h :
    HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, IsCheapDecodable 𝒜.Γ c' fun ω => pl ω (cand y) = y) :
    HasLocalProductExpansion 𝒜 (card S + c + 2 * c' + 414) N TaggedIndex V fun ω (a : X' → S × Λ → 𝒜.W) =>
      shareChannel ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, hMulLe33⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω => Function.LeftInverse.injective (hc ω)
  have k : ∀ m, m ≤ 𝒜.Γ.budget c → card S * m ≤ 𝒜.Γ.budget (card S + c + 2 * c' + 414) := fun m h =>
    (Nat.mul_le_mul_left _ h).trans ((mul_budget_le _).trans (budget_mono (by omega)))
  refine ⟨S × C, inferInstance, _, _, by simpa using k _ h1, by simpa using k _ h2,
    fun v i => ((h3 (cand (v, i.1)) i.2).ite_guard (ho (v, i.1)) id none).mono (by omega),
    fun v j => ((h4 (cand (v, j.1)) j.2).ite_guard (ho (v, j.1))
      (fun f (a : S × Λ → _) => f fun l => a (j.1, l)) 1).mono (by omega),
    fun v j κ => ?_, fun κ hκ => le_trans ?_ (h6 κ hκ), fun κ o => ?_, fun κ x => ?_⟩
  ·
    split_ifs
    exacts [LocalFunctionFamily.comp (𝓦 := 𝒜.currentFamily) (h5 ..) _, 𝒜.𝓕.constantLift 1 (.inr rfl)]
  ·
    simp only [count_prod2, ← sum_add_distrib]
    refine sum_le_of_injective_placement _ (hi κ) _ _ (fun y => ?_) fun x s h => ?_
    · simp only [Prod.mk.eta, hc, ite_true]
      exact add_le_add le_rfl (count_mono2 fun j => mt fun e => by rw [e]; rfl)
    · simp [not_exists.1 h _]
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨((pl κ p.1).1, (pl κ p.1).2, p.2), by simpa [hc] using a, fun q hq => ?_⟩
    dsimp only at hq
    split_ifs at hq with e
    cases b (_, _) hq
    rw [e]
  ·
    have : Inhabited 𝒜.W := ⟨0⟩
    rw [hMulLe33, sum_product_of_injective_placement 0 _ (hi κ) (fun v w => indicator2 (∀ i,
        IsSaturated2 x (st v i κ) (w i)) * ∏ j, op v j κ w) (fun s w => indicator2 (∀ i,
      IsSaturated2 x (if pl κ (cand s) = s then st (cand s) i κ else none) (w i)) * ∏ j, if pl κ (cand s) = s then
      op (cand s) j κ w else 1) (by simp [hc]) fun s h w => by simp [not_exists.1 h _, IsSaturated2]]
    simp only [prod_mul_distrib, prod_boolIndicator, Fintype.prod_prod_type, Prod.forall, id, ite_apply, Pi.one_apply]

variable {Q LocalIndex Channel P : Type} [Fintype Q] [Fintype LocalIndex] [Fintype Channel] [Fintype P] {en : P →
    Bool → Channel} {c₁ c₂ : ℕ}
def HasLocalAuxiliaryExpansion {𝓦 : LocalFunctionFamily} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (Channel →
    Λ → 𝓦.W) → LaurentPoly)
    (g' : (Channel → Λ ⊕ U → 𝓦.W) → Prop) (lv : Channel → U → Prop) (op : Channel → C → (Λ ⊕ U → 𝓦.W) → LaurentPoly) : Prop :=
  (∀ v c, 𝓦.FieldInequalityAt _ (op v c)) ∧ ∑ v, (o097893 (lv v) + o097893 (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : Channel → U → 𝓦.W, (∏ v, indicator2 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * indicator2 (g' fun v => Sum.elim (x v) (y v))
lemma HasLocalProductExpansion.expand_local_factors {U C' : Type} [Fintype U] [Fintype C'] (hU : Condition 𝒜.z c₂ U)
    (hC : Condition 𝒜.z c₂ C')
    (indexMap6 : Q → Channel → LocalIndex → X) (hWitness : ∀ q v, (indexMap6 q v).Injective)
    {g : Q → LocalIndex → (R → F) → (Channel → Λ → 𝒜.W) → LaurentPoly} {g' : Q → LocalIndex → (R → F) → (Channel → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → LocalIndex → (R → F) → ℕ}
    {lv : Q → LocalIndex → (R → F) → Channel → U → Prop} {op' : Q → LocalIndex → (R → F) → Channel → C' → (Λ ⊕ U → 𝒜.W) → LaurentPoly}
    (one_le_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_I_one : ∀ q o v u,
        IsCheapDecodable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasLocalAuxiliaryExpansion (𝓦 := 𝒜.currentFamily) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q o ω fun v => a (indexMap6 q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Channel) + c₁ + c₂ + 2) (N + N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Channel) × U → 𝒜.W) => shareChannel ω (fun x l => a x (.inl l)) *
        indicator2 (∀ q o, g' q o ω fun v l => a (indexMap6 q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, hMulLe33⟩ := h
  let pl : (Q × LocalIndex) × Channel → X × Q × Channel := fun s => (indexMap6 s.1.1 s.2 s.1.2, s.1.1, s.2)
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ h
    obtain ⟨h, rfl, rfl⟩ : indexMap6 q v o = indexMap6 q' v' o' ∧ q = q' ∧ v = v' := by simpa [pl] using h
    rw [hWitness _ _ h]
  have k : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.budget c → Condition 𝒜.z c₂ B →
      card (A ⊕ (Q × Channel) × B) ≤ 𝒜.Γ.budget (c + card (Q × Channel) + c₁ + c₂ + 2) := fun A B _ _ a b => by
    rw [Fintype.card_sum]
    exact (add_le_budget a (le_trans ((Condition.constantLift _).abelianProd b) pow_le_budget)).trans (budget_mono (by omega))
  obtain ⟨L, L1, L2⟩ : ∃ L : X × Q × Channel → (R → F) → (U → Prop) × (C' → (Λ ⊕ U → 𝒜.W) → LaurentPoly),
      (∀ s, L (pl s) = fun ω => (lv s.1.1 s.1.2 ω s.2, op' s.1.1 s.1.2 ω s.2)) ∧
      ∀ y, (¬ ∃ s, pl s = y) → L y = fun _ => (fun _ => False, fun _ => 1) :=
    ⟨Function.extend pl _ _, hi.extend_apply _ _, fun y => Function.extend_apply' _ _ _⟩
  have hLDecodable : ∀ y, (∀ u, IsCheapDecodable 𝒜.Γ c₁ fun ω => (L y ω).1 u) ∧ (∀ u, IsCheapDecodable 𝒜.Γ c₁ fun ω => (L y ω).2 u) ∧
      ∀ ω u, 𝒜.FieldInequalityAt _ ((L y ω).2 u) := fun y => by
    by_cases e : ∃ s, pl s = y
    · obtain ⟨s, rfl⟩ := e; rw [L1]; exact ⟨one_le_I_one _ _ _, three_le_two_pow_I_one _ _ _, fun ω => (hg ..).1 _⟩
    · rw [L2 y e]; exact ⟨fun _ => IsCheapDecodable.const _, fun _ => IsCheapDecodable.const _, fun _ _ => 𝒜.𝓕.constantLift 1 (.inr rfl)⟩
  refine ⟨C ⊕ (Q × Channel) × C', inferInstance, fun v => Sum.elim (st v) fun i ω =>
    if (L (v, i.1) ω).1 i.2 then some none else none, fun v => Sum.elim (fun j ω a => op v j ω fun l => a (.inl l))
    fun j ω a => (L (v, j.1) ω).2 j.2 fun l => a (l.map id (j.1, ·)), k _ _ h1 hU, k _ _ h2 hC, ?_, ?_, ?_,
    fun κ hκ => ?_, fun κ o => ?_, fun ω x => ?_⟩
  ·
    rintro v (i | i)
    exacts [(h3 ..).mono (by omega), (((hLDecodable _).1 _).map fun p =>
        if p then some none else none).of_cheap_decodable.mono (by omega)]
  ·
    rintro v (i | i)
    exacts [IsBudgetDecodable.mono (CoordPolynomial.map (h4 ..) fun f (a : _ ⊕ _ → _) => f fun l => a (.inl l)) (by omega),
      (((hLDecodable _).2.1 _).map fun f (a : _ ⊕ _ → _) => f fun l => a (l.map id (i.1, ·))).of_cheap_decodable.mono (by omega)]
  ·
    rintro v (i | i) κ
    exacts [LocalFunctionFamily.comp (𝓦 := 𝒜.currentFamily) (h5 ..) _, LocalFunctionFamily.comp (𝓦 :=
        𝒜.currentFamily) ((hLDecodable _).2.2 _ _) _]
  ·
    simp only [count_sum2, count_prod2 (α := Q × Channel), Sum.elim_inl, Sum.elim_inr]
    rw [sum_congr rfl fun v _ => by rw [add_add_add_comm, ← sum_add_distrib], sum_add_distrib]
    refine add_le_add (le_trans (sum_le_sum fun v _ => add_le_add le_rfl
      (count_mono2 fun j => mt fun e => by rw [e]; rfl)) (h6 κ hκ)) (le_trans (sum_le_of_injective_placement pl hi (fun s =>
      o097893 (lv s.1.1 s.1.2 κ s.2) + o097893 (op' s.1.1 s.1.2 κ s.2 · ≠ 1)) _ (fun y => ?_) fun x s h => ?_)
      (le_trans ?_ (hm κ hκ)))
    · simp only [Prod.mk.eta, L1]
      exact add_le_add (count_mono2 (by simp)) (count_mono2 fun j => mt fun e => by rw [e]; rfl)
    · simp [L2 _ h, funext_iff]
    · simp only [Fintype.sum_prod_type]
      exact sum_le_sum fun q _ => sum_le_sum fun o _ => (hg ..).2.1
  ·
    obtain ⟨p, a, b⟩ := h7 κ o
    refine ⟨(p.1, .inl p.2), a, ?_⟩
    rintro ⟨v, i | i⟩ hq
    · cases b (_, _) hq; rfl
    · simp at hq
  have e1 : ∀ G : (X → Λ ⊕ (Q × Channel) × U → 𝒜.W) → LaurentPoly,
      ∑ a, G a = ∑ a : X → Λ → 𝒜.W, ∑ y : X → _ → 𝒜.W, G fun x => Sum.elim (a x) (y x) := fun G => by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun a => (fun x l => a x (.inl l), fun x l => a x (.inr l)),
      fun p x => Sum.elim (p.1 x) (p.2 x), fun a => by ext x (l | l) <;> rfl, fun _ => rfl⟩ _ _
      fun a => by congr 1; ext x (l | l) <;> rfl
  rw [hMulLe33, e1]
  refine sum_congr rfl fun a _ => ?_
  simp only [(hg _ _ _).2.2]
  rw [← Fintype.prod_prod_type' (fun (q : Q) (o : LocalIndex) => _), ← sum_prod_pi, ← sum_uncurry]
  have : Inhabited 𝒜.W := ⟨0⟩
  have := sum_product_of_injective_placement 0 pl hi _ (fun s w => indicator2 (∀ u, ¬ (L s ω).1 u → w u =
      0) * ∏ j, (L s ω).2 j (Sum.elim (a s.1) w))
    (fun _ => rfl) (fun s h w => by simp [L2 s h])
    fun y => ∏ s : Q × LocalIndex, indicator2 (g' s.1 s.2 ω fun v => Sum.elim (a (indexMap6 s.1 v s.2)) (y (s, v)))
  simp only [L1, Fintype.prod_prod_type (α₁ := Q × LocalIndex), ← prod_mul_distrib] at this
  rw [this, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ v s, (fun l => Sum.elim (a v) (y v) (Sum.map id (s, ·) l)) = Sum.elim (a v) fun u => y v (s, u) :=
    fun v s => by ext (l | l) <;> rfl
  have hOptionIff : ∀ (p : Prop) w, IsSaturated2 x (if p then some none else none) w ↔ (¬ p → w = 0) := fun p w => by
    by_cases p <;> simp [*, IsSaturated2]
  simp only [Sum.forall, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, e2, hOptionIff, ← indicator_mul, prod_mul_distrib,
    Fintype.prod_prod_type (α₁ := Q × Channel), Prod.forall (α := Q × Channel), ← prod_boolIndicator (X := Q × Channel),
    Fintype.prod_prod_type (α₁ := Q) (α₂ := LocalIndex), ← prod_boolIndicator (X := Q), ← prod_boolIndicator (X := LocalIndex), pl]
  rw [prod_congr rfl fun q _ => prod_congr rfl fun o _ => congrArg (fun w => indicator2 (g' q o ω w))
    (funext fun v => e2 (indexMap6 q v o) (q, v))]
  ring

lemma HasLocalProductExpansion.expand_linked_factors {U C' : Type} [Fintype U] [Fintype C'] (hU :
    Condition 𝒜.z c₂ U) (hC : Condition 𝒜.z c₂ C')
    (indexMap6 : Q → Channel → LocalIndex → X) (hWitness : ∀ q v, (indexMap6 q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → LocalIndex → (R → F) → (Channel → Λ → 𝒜.W) → LaurentPoly} {ld : Q → LocalIndex → (R → F) → P →
        ℕ} {m : Q → LocalIndex → (R → F) → ℕ}
    {lv : Q → LocalIndex → (R → F) → Channel → U → Prop} {op' : Q → LocalIndex → (R → F) → Channel → C' → (Λ ⊕ U → 𝒜.W) → LaurentPoly}
    (one_le_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_I_one : ∀ q o v u,
        IsCheapDecodable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasLinkedLocalExpansion (𝓦 := 𝒜.currentFamily) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q o ω fun v => a (indexMap6 q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Channel) + c₁ + c₂ + 2) (N + N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Channel) × U → 𝒜.W) => shareChannel ω (fun x l => a x (.inl l)) *
        indicator2 (∀ q o, GroundRelation en (ld q o ω) fun v s => a (indexMap6 q v o) (.inr ((q, v), cl s))) :=
  HasLocalProductExpansion.expand_local_factors (g' := fun q o ω w => GroundRelation en (ld q o ω) fun v s =>
      w v (.inr (cl s))) hU hC indexMap6 hWitness one_le_I_one three_le_two_pow_I_one hg hm h

lemma HasLocalProductExpansion.rw {T : Type} (indexMap6 : Q → Channel → LocalIndex → X) (hWitness : ∀ q v, (indexMap6 q v).Injective)
    {ν : Q → LocalIndex → (R → F) → T} (hν : ∀ q o, IsCheapDecodable 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (Channel → Λ → 𝒜.W) → LaurentPoly) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      HasLocalFactorNetwork (𝓦 := 𝒜.currentFamily) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q (ν q o ω) fun v =>
        a (indexMap6 q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Channel) + c₁ + card P + 5) (N + card Channel * N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Channel) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => shareChannel ω (fun x l => a x (.inl l)) *
        indicator2 (∀ q o, GroundRelation en (ld q (ν q o ω)) fun v s => a (indexMap6 q v o) (.inr ((q, v), .inl s))) := by
  choose lv op H using fun q n => show ∃ lv, ∃ op : Channel → Fin 𝒜.z → _, (∃ o ω, ν q o ω = n) →
      HasLinkedLocalExpansion (𝓦 := 𝒜.currentFamily) (U := P × Fin 𝒜.z ⊕ Fin 𝒜.z) (card Channel * m q n) en (ld q n)
          (g q n) Sum.inl lv op by
    by_cases hn : ∃ o ω, ν q o ω = n
    · obtain ⟨o, ω, rfl⟩ := hn
      obtain ⟨lv, op, h⟩ := (hg q o ω).2.2.outputMatrix (hg q o ω).1 (hg q o ω).2.1
      exact ⟨lv, op, fun _ => h⟩
    · exact ⟨default, default, fun h => absurd h hn⟩
  exact HasLocalProductExpansion.expand_linked_factors (((Condition.constantLift P).abelianProd Condition.fin).sum2
      Condition.fin) (Condition.fin.mono (by omega)) indexMap6 hWitness _
    (fun q o v u => (hν q o).map (lv q · v u)) (fun q o v u => (hν q o).map (op q · v u))
    (fun q o ω => H _ _ ⟨o, ω, rfl⟩)
    (fun ω hω => by simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)) h
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
