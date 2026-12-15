/- Reading edition
Expands logarithmic derivative pairings on Lie brackets and combines scaled linear and
alternating determinant estimates with local volume identities.
-/

module
public import P.Vojta.R.RationalPlacesVolumeExcessReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.stages2.ComputableBound
open Module StatementData Filter ArithmeticCore.V.AbcCriteria.Assumptions2

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem log_deriv_pairing_add {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    logDerivPairing f g (v + h) = logDerivPairing f g v + logDerivPairing f g h := by
  simp only [logDerivPairing, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem log_deriv_pairing_smul {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    logDerivPairing f g (a • v) = a * logDerivPairing f g v := by
  simp only [logDerivPairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem log_deriv_pairing_neg {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    logDerivPairing f g (-v) = -logDerivPairing f g v := by
  simp only [logDerivPairing, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem log_deriv_pairing_eq_on_span {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, logDerivPairing f g (b x) = logDerivPairing f' g' (b x)) {v : Derivation ℚ K K}
    (hWitness : v ∈ Submodule.span K (Set.range b)) : logDerivPairing f g v = logDerivPairing f' g' v := by
  induction hWitness using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [logDerivPairing]
  | add x y _ _ hx hy => rw [log_deriv_pairing_add, log_deriv_pairing_add, hx, hy]
  | smul a x _ hx => rw [log_deriv_pairing_smul, log_deriv_pairing_smul, hx]

theorem log_deriv_pairing_normalize {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    logDerivPairing f γ v = γ l * logDerivPairing f (fun k => γ k / γ l) v := by
  simp only [logDerivPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem log_deriv_pairing_lie_bracket (bracket : DerivationIndependence) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : logDerivPairing f γ x = 0) (hy : logDerivPairing f γ y = 0) :
    logDerivPairing f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : logDerivPairing f (fun k => γ k / γ l) x = 0 := by
    rw [log_deriv_pairing_normalize f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : logDerivPairing f (fun k => γ k / γ l) y = 0 := by
    rw [log_deriv_pairing_normalize f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [log_deriv_pairing_normalize f γ hl, bracket K (Fin n) f _ x y hx' hy', logDifferentialPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def logDerivCoefficient {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def logDerivArgument {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem deriv_eq_coeff_mul_log_deriv {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = logDerivCoefficient g χ k * (D (logDerivArgument f g χ k) / logDerivArgument f g χ k) := by
  unfold logDerivCoefficient logDerivArgument
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem log_deriv_choice_cases {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → logDerivCoefficient g χ k = 0 ∧ logDerivArgument f g χ k = f k) ∧
    (χ k = 1 → logDerivCoefficient g χ k = g k ∧ logDerivArgument f g χ k = g k) ∧
    (χ k = 2 → logDerivCoefficient g χ k = 1 + g k ∧ logDerivArgument f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [logDerivCoefficient, logDerivArgument, h]

end Algebra

section Preliminaries

theorem volume_nonneg {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ determinantValue w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem abs_one_add_eq_one_of_lt_one2 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem scaled_single_column_volume_bound {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < determinantValue w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * determinantValue w (fun α => A α ∘ .inl) ≤
        archimedeanFactor2 w N * determinantValue w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < determinantValue w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (hRhoAux8 : w ρ ≤ B) (hKernelEq : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * determinantValue w (fun α => A α ∘ .inl) ≤ archimedeanFactor2 w N * B * determinantValue w A := by
  have hRhoAux17 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one hRhoAux17]; exact hγ k)
    (fun _ a => by rw [hsum, hKernelEq a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := determinantValue w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := volume_nonneg w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ archimedeanFactor2 w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (archimedeanFactor2 w N * determinantValue w A) := mul_le_mul_of_nonneg_left h hRhoAux17.le
    _ ≤ B * (archimedeanFactor2 w N * determinantValue w A) := mul_le_mul_of_nonneg_right hRhoAux8 (mul_nonneg hs hA.le)
    _ = archimedeanFactor2 w N * B * determinantValue w A := by ring

theorem scaled_alternating_det_volume_bound {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < determinantValue w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        determinantValue w (fun α => A α ∘ .inl) ^ 2 ≤ archimedeanFactor2 w N * determinantValue w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (ignoreExtra hStructure7 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < determinantValue w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (hRhoAux8 : w ρ ≤ B)
    (hMemRadical : ∀ a x, ∑ k, (C k * A (ignoreExtra k) (.inl a) * A (hStructure7 k) x - C k * A (hStructure7 k) (.inl a) * A (ignoreExtra k) x) = 0 ∧
      ∑ k, (C k * A (ignoreExtra k) x * A (hStructure7 k) (.inl a) - C k * A (hStructure7 k) x * A (ignoreExtra k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (ignoreExtra k) (.inr a) * A (hStructure7 k) (.inr b) -
        C k * A (hStructure7 k) (.inr a) * A (ignoreExtra k) (.inr b))).det * determinantValue w (fun α => A α ∘ .inl) ^ 2 ≤
      archimedeanFactor2 w N * B ^ Fintype.card μ * determinantValue w A ^ 2 := by
  have hRhoAux17 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim ignoreExtra hStructure7
  set r : Fin n ⊕ Fin n → ι := Sum.elim hStructure7 ignoreExtra
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (ignoreExtra k) x * A (hStructure7 k) y - C k * A (hStructure7 k) x * A (ignoreExtra k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one hRhoAux17]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one hRhoAux17]; exact hC k)
    (fun a x => ⟨by rw [key, (hMemRadical a x).1, zero_div], by rw [key, (hMemRadical a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (ignoreExtra k) (.inr a) * A (hStructure7 k) (.inr b) -
    C k * A (hStructure7 k) (.inr a) * A (ignoreExtra k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := determinantValue w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos hRhoAux17 _
  have hs : 0 ≤ archimedeanFactor2 w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (archimedeanFactor2 w N * determinantValue w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (archimedeanFactor2 w N * determinantValue w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hRhoAux17.le hRhoAux8 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = archimedeanFactor2 w N * B ^ Fintype.card μ * determinantValue w A ^ 2 := by ring

end Preliminaries

section Values
variable (𝒮 : ProductCompatibility)

theorem eventually_val_sum_mul (values : PlaceResidueProperties) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem eventually_val_sum_sub_triple_products (values : PlaceResidueProperties) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem admissible_row_eq_val_log_deriv (X : ScaledEmbedding 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.admissibleTermAssignment i w f) (a : κ) :
    importedIteratedJumpAckermannBound X Φ (logDerivFamily X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold importedIteratedJumpAckermannBound; exact if_pos h

theorem normalized_log_volume_sq_eq_twice (X : ScaledEmbedding 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X u) i w) ^ 2)) / 𝒮.J i =
      2 * (placeVolumeSum X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, placeVolumeSum]
  rw [← mul_finsum]; push_cast; ring

end Values

end ArithmeticCore.V.AbcCriteria.stages2.ComputableBound

namespace ArithmeticCore.V.AbcCriteria.stages2
open Module StatementData Filter ArithmeticCore.V.AbcCriteria.Assumptions2 ComputableBound

theorem contact_approximation_reduction_holds : ContactApproximationReduction := by
  intro values slot_optional_label_card_le limitData productFormula forms2 exists_stage_bound bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb hWitness ht hSpan
    hinv hKernelEq hlast hMemRadical hDetAux4 hTSpec11 hUpper
  classical
  obtain ⟨hq, -, -, hNonzero, -, -, -, hDetValNe⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨hLabelBound, hnon, -⟩ := slot_optional_label_card_le
  have hb₁ : GridBoundary X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : GridBoundary X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, hProductLimit⟩ := limitData 𝒮 X Φ _ b r' v hΦ hb hWitness hSpan
  obtain ⟨hV₁, hLimitFull⟩ := limitData 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨hVAux3, hLimitLeft2⟩ := limitData 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := forms2 Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := exists_stage_bound Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have hAgree : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), logDerivPairing p.1 p.2 z = logDerivPairing f₀ g₀ z :=
    fun p hp _ hz => log_deriv_pairing_eq_on_span (hTSpec11 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have hVanishLeft : ∀ p ∈ 𝒯, ∀ x, logDerivPairing p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((hTSpec11 p hp).1 _).trans (hKernelEq x)
  have hLin2 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (logDerivPairing f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (hTSpec11 p hp).1 z, logDerivPairing, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * logDerivCoefficient (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => logDerivArgument p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have hMulAux10 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (logDerivPairing f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← hAgree p hp _ (hmem x y), log_deriv_pairing_lie_bracket bracket p.1 p.2 _ _ hl
      (fun k D => deriv_eq_coeff_mul_log_deriv p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (hVanishLeft p hp x) (hVanishLeft p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨growthProp, hMatrixSpec6⟩ : ∃ growthProp : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      growthProp = Matrix.of fun a a' => t * X.ι (logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : growthProp.det =
      t ^ c * X.ι (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : growthProp = t • X.ι.mapMatrix (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [hMatrixSpec6]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have hCastNonneg2 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have hEventuallyValNe : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (hNonzero _ h0).mono fun i hi _ => hi
  have projSplit : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => eventually_val_sum_mul 𝒮 values _ _
  have hMulEq3 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have hEventuallyValOneAdd : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have hEventuallyValAdd : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have hEventuallyValRelation : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => eventually_val_sum_sub_triple_products 𝒮 values _ _ _ _ _
  have hEventuallyValDet : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i growthProp.det = (growthProp.map (𝒮.𝔸.val i)).det := hDetValNe (Fin c) growthProp
  have LocalLogApproximationAndSeparation : ∀ᶠ i in 𝒮.U, ∀ w,
      placeNorm w (𝒮.𝔸.val i (t * X.ι (logDerivPairing f₀ g₀ (b (.inr ()))))) *
          determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        archimedeanFactor2 (stageFactor w) N₁ * bound 𝒮 μ i w ^ 1 * determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X b) i w) ∧
      placeNorm w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        archimedeanFactor2 (stageFactor w) N₂ * bound 𝒮 μ i w ^ c *
          determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [hUpper, hCastNonneg2, hEventuallyValNe, projSplit, hMulEq3, hEventuallyValOneAdd, hEventuallyValAdd, hEventuallyValRelation, hEventuallyValDet, hV, hV₁] with
      i hs e0 hValNe7 hValEq22 hEventually18 hValOneAdd hAddMem2 hValRelation hDetEventually2 hNormLe hStageData3
    intro w
    obtain ⟨p, hp, hAux3⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (hTSpec11 p hp).1]; simp [logDerivPairing, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have hRhoPos2 : 0 < stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((stageFactor w).pos_iff.2 (hValNe7 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (stageFactor w).pos_iff.1 hRhoPos2
    have hCoordNe4 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have hRhoAux8 : stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [hLabelBound]; exact (hAux3 l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * importedIteratedJumpAckermannBound X Φ (logDerivFamily X b) i w ⟨p.1 k, (hAux3 k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (logDerivPairing f₀ g₀ (b z))) := fun z => by
      rw [← hLin2 p hp z, hValEq22 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [admissible_row_eq_val_log_deriv 𝒮 X Φ b i w (hAux3 k).1 (hAux3 k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := scaled_single_column_volume_bound (stageFactor w) N₁ (hN₁ ℚ (stageFactor w)) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (hAux3 k).1⟩) _ _ (hNormLe.1 w) hρ hle hRhoAux8
        (fun a => (hA (.inl a)).trans (by rw [hKernelEq a, map_zero, mul_zero, e0]))
      rw [hA, hLabelBound] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.admissibleTermAssignment i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have hCases : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.admissibleTermAssignment i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.admissibleTermAssignment i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.admissibleTermAssignment i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => log_deriv_choice_cases p.1 (fun k => p.2 k / p.2 l) χ k
      have hOneLeK : ∀ k, C p l χ k = t * X.ι (p.2 l * logDerivCoefficient (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have hMapEq41 : ∀ k, φ p l χ k = logDerivArgument p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have hcBound3 : ∀ k, ¬ X.admissibleTermAssignment i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.admissibleTermAssignment i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [ScaledEmbedding.admissibleTermAssignment, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := hEventually18 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ hCoordNe4] at hmul
        have hg1 : stageFactor (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right hRhoPos2).1 h
        have hlt : stageFactor (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [hLabelBound]; exact hne1)
        have h1 : stageFactor (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, hValOneAdd p hp k l]; exact abs_one_add_eq_one_of_lt_one2 (hnon q) hlt
        have hNeZero : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((hTSpec11 p hp).2 k l).2.resolve_left hNeZero, ?_, hNeZero⟩
        intro q' hq' _
        cases hq'
        rw [← hLabelBound]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases hCases k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases hCases k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases hCases k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (hcBound3 k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.admissibleTermAssignment i w (φ p l χ k) := by
        intro k; rw [hMapEq41 k]
        rcases hCases k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(hAux3 k).1, (hAux3 k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((hTSpec11 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(hcBound3 k hna).2.1, (hcBound3 k hna).2.2.1⟩
      have hUpperBound3 : ∀ k, stageFactor w (𝒮.𝔸.val i (C p l χ k)) ≤ stageFactor w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [hOneLeK k]
        rcases hCases k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact hRhoPos2.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ hCoordNe4]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := hcBound3 k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ hCoordNe4, map_add, mul_add, hAddMem2 p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAux3 k).1⟩ x *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAux3 k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (logDerivPairing f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← hMulAux10 p hp l χ hCoordNe4 h0 h1 h2 x y, hValRelation p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [admissible_row_eq_val_log_deriv 𝒮 X Φ _ i w (hAux3 k).1 (hAux3 k).2.1, admissible_row_eq_val_log_deriv 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := scaled_alternating_det_volume_bound (stageFactor w) N₂ (hN₂ ℚ (stageFactor w))
        (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (hAux3 k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (hStageData3.1 w) hρ hUpperBound3 hRhoAux8
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [hMemRadical a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, log_deriv_pairing_neg, hMemRadical a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have hDet4 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAux3 k).1⟩ (.inr a) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAux3 k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, hDetEventually2]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), hMatrixSpec6]; rfl
      rw [hDet4, hLabelBound, Fintype.card_fin] at h
      exact h
  have lin := productFormula 𝒮
    (fun i w => determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X b) i w)) _ _ μ N₁ 1
    (t * X.ι (logDerivPairing f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [LocalLogApproximationAndSeparation, hV, hV₁] with i hL hWitness hv₁
      exact ⟨hv₁.2, hWitness.2, fun w => ⟨hv₁.1 w, hWitness.1 w, (hL w).1⟩⟩) hLimitFull hProductLimit
  have exists_biadditive_polarization := productFormula 𝒮
    (fun i w => determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => determinantValue (stageFactor w) (importedIteratedJumpAckermannBound X Φ (logDerivFamily X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => logDerivPairing f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 hDetAux4))
    (by
      filter_upwards [LocalLogApproximationAndSeparation, hV₁, hVAux3] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((hLimitLeft2.const_mul 2).congr fun i => (normalized_log_volume_sq_eq_twice 𝒮 X Φ _ i).symm)
    ((hLimitFull.const_mul 2).congr fun i => (normalized_log_volume_sq_eq_twice 𝒮 X Φ _ i).symm)
  push_cast at lin exists_biadditive_polarization
  linarith

end ArithmeticCore.V.AbcCriteria.stages2
