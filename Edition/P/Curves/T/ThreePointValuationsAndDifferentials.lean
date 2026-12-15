/- Reading edition
Separates valuation rings of a singly generated field and computes local generators and
differential valuations associated with the three coordinates u, u − 1, and u⁻¹.
-/

import P.Curves.W.WeightedCopyIngredientChain
import P.Curves.M.MarkedNodalFamiliesAndHeightInputs

namespace ArithmeticCore.SmoothCurveData.MainAssembly.EquivariantFiltrationPair
open Polynomial IntermediateField KaehlerDifferential
variable {F K : Type} [Field F] [Field K] [Algebra F K] {u : K} {W W' : ValuationSubring K}

theorem aeval_mem (o : Over F W) (h : u ∈ W) (p : F[X]) : aeval u p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (o a) (pow_mem h n)

theorem valuation_eq_one_iff3 {f : K} : W.valuation f = 1 ↔ f ≠ 0 ∧ f ∈ W ∧ f⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨by rintro rfl; simp at h, h.le, by simp [h]⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  exact le_antisymm h1 ((inv_le_one₀ (by simpa [zero_lt_iff] using h0)).1 h2)

theorem valuation_algebraMap_eq_one3 (o : Over F W) {a : F} (h : a ≠ 0) : W.valuation (algebraMap F K a) = 1 :=
  valuation_eq_one_iff3.2 ⟨by simpa using h, o a, by simpa using o a⁻¹⟩

theorem mem_of_valuation_lt_one3 {f : K} (h : W.valuation f < 1) : f ∈ W := (W.valuation_le_one_iff _).1 h.le

theorem valuation_inv_lt_one2 {f : K} (h : f ∉ W) : W.valuation f⁻¹ < 1 := by
  rw [← W.valuation_le_one_iff, not_le] at h
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

theorem div_mem_regularSubalgebra {f g : K} (h : W.valuation f ≤ W.valuation g) : f / g ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ h zero_le

theorem degLeCoeff_sub (hu : F⟮u⟯ = ⊤) (a : F) : F⟮u - algebraMap F K a⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using add_mem (mem_adjoin_simple_self F (u - algebraMap F K a)) (IntermediateField.algebraMap_mem _ a)

theorem adjoin_inv_eq_top3 (hu : F⟮u⟯ = ⊤) : F⟮u⁻¹⟯ = ⊤ := by
  rw [eq_top_iff, ← hu, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self F u⁻¹)

theorem exists_unit_denominator (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) :
    ∃ p q : F[X], W.valuation (aeval u q) = 1 ∧ f = aeval u p / aeval u q := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F f).1 (hu ▸ mem_top)
  by_cases hs : aeval u s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  obtain ⟨p, q, c, hc, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' r s (by rintro rfl; simp at hs)
  rw [map_mul, mul_eq_zero, not_or] at hs
  rw [map_mul, map_mul, mul_div_mul_left _ _ hs.1] at hf ⊢
  refine ⟨p, q, ?_, rfl⟩
  obtain ⟨a, b, hab⟩ := hc.isCoprime
  have e := congrArg (aeval u) hab
  simp only [map_add, map_mul, map_one] at e
  refine valuation_eq_one_iff3.2 ⟨hs.2, aeval_mem o h q, ?_⟩
  have : (aeval u q)⁻¹ = aeval u a * (aeval u p / aeval u q) + aeval u b := by
    have := hs.2
    field_simp
    linear_combination -e
  rw [this]
  exact add_mem (mul_mem (aeval_mem o h a) hf) (aeval_mem o h b)

theorem valuation_aeval_sub_coeff_le (o : Over F W) (h : u ∈ W) (p : F[X]) :
    W.valuation (aeval u p - algebraMap F K (p.coeff 0)) ≤ W.valuation u := by
  have e := congrArg (aeval u) (X_mul_divX_add p)
  simp only [map_add, map_mul, aeval_X, aeval_C] at e
  rw [← e, add_sub_cancel_right, map_mul]
  exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (aeval_mem o h _))

theorem preimage_basic_open_iff_is_unit (o : Over F W) (h : W.valuation u < 1) (p : F[X]) :
    W.valuation (aeval u p) = 1 ↔ p.coeff 0 ≠ 0 := by
  have e := (valuation_aeval_sub_coeff_le o (mem_of_valuation_lt_one3 h) p).trans_lt h
  refine ⟨fun h1 h0 => by simp [h0, h1] at e, fun h0 => ?_⟩
  rw [← valuation_algebraMap_eq_one3 o h0] at e ⊢
  exact Valuation.map_eq_of_sub_lt _ e

theorem valuation_le_of_lt_one (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) {f : K} (hf : W.valuation f < 1) :
    W.valuation f ≤ W.valuation u := by
  obtain ⟨p, q, hq, rfl⟩ := exists_unit_denominator hu o (mem_of_valuation_lt_one3 h) (mem_of_valuation_lt_one3 hf)
  rw [map_div₀, hq, div_one] at hf ⊢
  have h0 : p.coeff 0 = 0 := by_contra fun h0 => hf.ne ((preimage_basic_open_iff_is_unit o h p).2 h0)
  simpa [h0] using valuation_aeval_sub_coeff_le o (mem_of_valuation_lt_one3 h) p

theorem le_of_unit_preserving (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (h' : u ∈ W')
    (H : ∀ q : F[X], W.valuation (aeval u q) = 1 → W'.valuation (aeval u q) = 1) : W ≤ W' := by
  intro f hf
  obtain ⟨p, q, hq, rfl⟩ := exists_unit_denominator hu o h hf
  exact div_mem_regularSubalgebra (by rw [H q hq, W'.valuation_le_one_iff]; exact aeval_mem o' h' p)

theorem unique2 (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : W.valuation u < 1) (h' : W'.valuation u < 1) :
    W = W' :=
  le_antisymm (le_of_unit_preserving hu o o' (mem_of_valuation_lt_one3 h) (mem_of_valuation_lt_one3 h') fun q e => (preimage_basic_open_iff_is_unit o' h' q).2 ((preimage_basic_open_iff_is_unit o h q).1 e))
    (le_of_unit_preserving hu o' o (mem_of_valuation_lt_one3 h') (mem_of_valuation_lt_one3 h) fun q e => (preimage_basic_open_iff_is_unit o h q).2 ((preimage_basic_open_iff_is_unit o' h' q).1 e))

theorem mem_places_of_lt_one (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : W.valuation u < 1) : W ∈ rationalValuationRings F K := by
  refine ⟨o, fun f hf => ?_⟩
  obtain ⟨p, q, hq, rfl⟩ := exists_unit_denominator hu o (mem_of_valuation_lt_one3 h) hf
  have h0 := (preimage_basic_open_iff_is_unit o h q).1 hq
  refine ⟨p.coeff 0 / q.coeff 0, ?_⟩
  have e := (valuation_aeval_sub_coeff_le o (mem_of_valuation_lt_one3 h) (p - C (p.coeff 0 / q.coeff 0) * q)).trans_lt h
  rw [div_sub' (valuation_eq_one_iff3.1 hq).1, map_div₀, hq, div_one, mul_comm]
  simpa [h0] using e

theorem exists_derivative_eq_smul (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {f : K} (hf : f ∈ W) : ∃ e ∈ W, D F K f = e • D F K u := by
  obtain ⟨p, q, hq, rfl⟩ := exists_unit_denominator hu o h hf
  refine ⟨(aeval u q)⁻¹ ^ 2 * (aeval u q * aeval u (derivative p) - aeval u p * aeval u (derivative q)),
    mul_mem (pow_mem (valuation_eq_one_iff3.1 hq).2.2 _) (sub_mem (mul_mem (aeval_mem o h _) (aeval_mem o h _))
      (mul_mem (aeval_mem o h _) (aeval_mem o h _))), ?_⟩
  rw [Derivation.leibniz_div, Derivation.comp_aeval_eq, Derivation.comp_aeval_eq, mul_smul, sub_smul, mul_smul,
    mul_smul]

theorem forms2 (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) (h0 : D F K u ≠ 0) (s : K) :
    s • D F K u ∈ formsOn2 F (W : Set K) ↔ s ∈ W := by
  refine ⟨fun hs => ?_, fun hs => Submodule.subset_span ⟨s, hs, u, h, rfl⟩⟩
  suffices H : ∀ ω ∈ formsOn2 F (W : Set K), ∃ e ∈ W, ω = e • D F K u by
    obtain ⟨e, he, H⟩ := H _ hs
    rwa [smul_left_injective K h0 H]
  intro ω hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, f, hf, rfl⟩ := hx
    obtain ⟨e, he, H⟩ := exists_derivative_eq_smul hu o h hf
    exact ⟨c * e, mul_mem hc he, by rw [H, mul_smul]⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, he, rfl⟩ := hx
    obtain ⟨e', heBound2, rfl⟩ := hy
    exact ⟨e + e', add_mem he heBound2, by rw [add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨e, he, rfl⟩ := hx
    exact ⟨algebraMap F K a * e, mul_mem (o a) he, by rw [mul_smul, algebraMap_smul]⟩

theorem valuation_mul_eq_one (hu : F⟮u⟯ = ⊤) (o : Over F W) (h : u ∈ W) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ formsOn2 F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c * τ) = 1 := by
  have h0 : D F K u ≠ 0 := fun h => ht (by rw [e, h, smul_zero])
  have h1 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  simp only [e, ← mul_smul, forms2 hu o h h0] at H
  refine valuation_eq_one_iff3.2 ⟨mul_ne_zero hc h1, (H c).2 (by simp [hc]), ?_⟩
  rw [mul_inv_rev, ← div_eq_mul_inv]
  exact (H _).1 (by simp [h1])

theorem div_mem2 {w : K} (hu : F⟮u⟯ = ⊤) (hw : F⟮w⟯ = ⊤) (o : Over F W) (o' : Over F W') (h1 : W.valuation u < 1)
    (h2 : W.valuation w < 1) (h3 : W'.valuation u⁻¹ < 1) (h4 : W'.valuation w⁻¹ < 1) (V : ValuationSubring K)
    (v : Over F V) : u / w ∈ V := by
  by_cases a : V.valuation w < 1
  · obtain rfl := unique2 hw v o a h2
    exact div_mem_regularSubalgebra (valuation_le_of_lt_one hw v h2 h1)
  by_cases b : u ∈ V
  · exact div_mem_regularSubalgebra (((V.valuation_le_one_iff _).2 b).trans (not_lt.1 a))
  obtain rfl := unique2 (adjoin_inv_eq_top3 hu) v o' (valuation_inv_lt_one2 b) h3
  simpa [div_eq_mul_inv, mul_comm] using div_mem_regularSubalgebra (valuation_le_of_lt_one (adjoin_inv_eq_top3 hu) v h3 h4)

theorem valuation_aeval_le (o : Over F W) (p : F[X]) :
    W.valuation (aeval u p) ≤ max 1 (W.valuation u) ^ p.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (o _))).trans
    ((pow_le_pow_left' (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))

def SeparatesPoles (F : Type) [Field F] [Algebra F K] (u : K) (W W' : ValuationSubring K) : Prop := ∃ m > 0, ∃ g : K,
  (∀ V, Over F V → V.valuation g ≤ max 1 (V.valuation u) ^ m) ∧ W.valuation g = max 1 (W.valuation u) ^ m ∧
    W'.valuation g ≠ max 1 (W'.valuation u) ^ m

theorem separates_of_mem_of_not_le (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (h : u ∈ W) (n : ¬ W ≤ W') :
    SeparatesPoles F u W W' := by
  have h1 := max_eq_left ((W.valuation_le_one_iff _).2 h)
  by_cases h' : u ∈ W'
  · have := mt (le_of_unit_preserving hu o o' h h') n
    push Not at this
    obtain ⟨q, hq, hq'⟩ := this
    refine ⟨q.natDegree + 1, by omega, aeval u q, fun V v => (valuation_aeval_le v q).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)), by rw [h1, one_pow, hq], ?_⟩
    rwa [max_eq_left ((W'.valuation_le_one_iff _).2 h'), one_pow]
  · rw [← W'.valuation_le_one_iff, not_le] at h'
    exact ⟨1, one_pos, 1, fun V _ => by simp, by simp [h1], by simpa [max_eq_right h'.le] using h'.ne⟩

theorem separates_of_not_le (hu : F⟮u⟯ = ⊤) (o : Over F W) (o' : Over F W') (n : ¬ W ≤ W') : SeparatesPoles F u W W' := by
  by_cases h : u ∈ W
  · exact separates_of_mem_of_not_le hu o o' h n
  have h0 : u ≠ 0 := by rintro rfl; exact h (zero_mem _)
  obtain ⟨m, hm, g, h1, h2, h3⟩ := separates_of_mem_of_not_le (adjoin_inv_eq_top3 hu) o o' (mem_of_valuation_lt_one3 (valuation_inv_lt_one2 h)) n
  have v0 : ∀ V : ValuationSubring K, V.valuation u ≠ 0 := fun V => by simpa using h0
  have e : ∀ V : ValuationSubring K, max 1 (V.valuation u) = V.valuation u * max 1 (V.valuation u⁻¹) := fun V => by
    rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ (v0 V), max_comm]
  refine ⟨m, hm, u ^ m * g, fun V v => ?_, ?_, ?_⟩ <;> rw [e, map_mul, map_pow, mul_pow]
  · exact mul_le_mul' le_rfl (h1 V v)
  · rw [h2]
  · exact fun H => h3 (mul_left_cancel₀ (pow_ne_zero _ (v0 _)) H)

def threeUnits (u : K) : Fin 3 → K := ![u, u - 1, u⁻¹]

theorem adjoin_three_point_coord_eq_top (hu : F⟮u⟯ = ⊤) (k : Fin 3) : F⟮threeUnits u k⟯ = ⊤ := by
  fin_cases k
  exacts [hu, by simpa [threeUnits] using degLeCoeff_sub hu 1, adjoin_inv_eq_top3 hu]

theorem not_valuation_inv_lt_one_of_mem (h0 : u ≠ 0) (h : u ∈ W) : ¬ W.valuation u⁻¹ < 1 := by
  rw [map_inv₀, not_lt]
  exact (one_le_inv₀ (by simpa [zero_lt_iff] using h0)).2 ((W.valuation_le_one_iff _).2 h)

theorem pairwise_first_rows_independent (o : Over F W) {a b : F} (h : W.valuation (u - algebraMap F K a) < 1)
    (h' : W.valuation (u - algebraMap F K b) < 1) : a = b := by
  have e := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at e
  exact by_contra fun n => e.ne (valuation_algebraMap_eq_one3 o (sub_ne_zero.2 n))

theorem mem_of_sub_algebraMap_val_lt_one (o : Over F W) {a : F} (h : W.valuation (u - algebraMap F K a) < 1) : u ∈ W := by
  simpa using add_mem (mem_of_valuation_lt_one3 h) (o a)

theorem three_coord_not_small_of_residue (o : Over F W) (h0 : u ≠ 0) {a : F} (a0 : a ≠ 0) (a1 : a ≠ 1)
    (h : W.valuation (u - algebraMap F K a) < 1) (k : Fin 3) : ¬ W.valuation (threeUnits u k) < 1 := fun e => by
  fin_cases k
  exacts [a0 (pairwise_first_rows_independent o h (by simpa [threeUnits] using e)), a1 (pairwise_first_rows_independent o h (by simpa [threeUnits] using e)),
    not_valuation_inv_lt_one_of_mem h0 (mem_of_sub_algebraMap_val_lt_one o h) e]

theorem eq_of_valuation_lt_one (o : Over F W) (h0 : u ≠ 0) {j k : Fin 3} (h : W.valuation (threeUnits u j) < 1)
    (h' : W.valuation (threeUnits u k) < 1) : j = k := by
  have a : W.valuation u < 1 → W.valuation (u - 1) < 1 → False := fun e e' =>
    zero_ne_one (pairwise_first_rows_independent (u := u) o (a := 0) (b := 1) (by simpa using e) (by simpa using e'))
  have b : W.valuation u < 1 → W.valuation u⁻¹ < 1 → False := fun e => not_valuation_inv_lt_one_of_mem h0 (mem_of_valuation_lt_one3 e)
  have c : W.valuation (u - 1) < 1 → W.valuation u⁻¹ < 1 → False := fun e =>
    not_valuation_inv_lt_one_of_mem h0 (mem_of_sub_algebraMap_val_lt_one o (a := 1) (by simpa using e))
  fin_cases j <;> fin_cases k
  exacts [rfl, (a h h').elim, (b h h').elim, (a h' h).elim, rfl, (c h h').elim, (b h' h).elim, (c h' h).elim, rfl]

theorem valuation_eq_one_of_not_lt {f : K} (h : f ∈ W) (n : ¬ W.valuation f < 1) : W.valuation f = 1 :=
  le_antisymm ((W.valuation_le_one_iff _).2 h) (not_lt.1 n)

def IsLocalTripleGenerator (u f : K) (W : ValuationSubring K) : Prop := f ∈ W ∧ ((∃ k, W.valuation (threeUnits u k) < 1) →
  W.valuation f < 1) ∧ ∀ b ∈ W, ((∃ k, W.valuation (threeUnits u k) < 1) → W.valuation b < 1) → b / f ∈ W

theorem valuation_cut_mul_sub_one (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u ∈ W) : IsLocalTripleGenerator u (u * (u - 1)) W := by
  have h1 := sub_mem h (one_mem W)
  have a : W.valuation u < 1 → W.valuation (u - 1) = 1 := fun e =>
    valuation_eq_one_of_not_lt h1 fun e' => absurd (eq_of_valuation_lt_one (j := 0) (k := 1) o h0 e e') (by decide)
  have b : W.valuation (u - 1) < 1 → W.valuation u = 1 := fun e' =>
    valuation_eq_one_of_not_lt h fun e => absurd (eq_of_valuation_lt_one (j := 0) (k := 1) o h0 e e') (by decide)
  refine ⟨mul_mem h h1, fun ⟨k, e⟩ => ?_, fun f hf H => div_mem_regularSubalgebra ?_⟩ <;> rw [map_mul]
  · fin_cases k
    exacts [by rw [a e, mul_one]; exact e, by rw [b e, one_mul]; exact e, (not_valuation_inv_lt_one_of_mem h0 h e).elim]
  · by_cases e : W.valuation u < 1
    · rw [a e, mul_one]
      exact valuation_le_of_lt_one hu o e (H ⟨0, e⟩)
    rw [valuation_eq_one_of_not_lt h e, one_mul]
    by_cases e' : W.valuation (u - 1) < 1
    · exact valuation_le_of_lt_one (adjoin_three_point_coord_eq_top hu 1) o e' (H ⟨1, e'⟩)
    · rwa [valuation_eq_one_of_not_lt h1 e', W.valuation_le_one_iff]

theorem valuation_cut_inv_and_unit_ratio (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h : u⁻¹ ∈ W) (h1 : W.valuation (1 - u⁻¹) = 1) :
    IsLocalTripleGenerator u u⁻¹ W ∧ (u ∈ W → W.valuation (u⁻¹ / (u * (u - 1))) = 1) := by
  have a : W.valuation (u - 1) = W.valuation u := by
    rw [show u - 1 = u * (1 - u⁻¹) by field_simp, map_mul, h1, mul_one]
  have b : ¬ W.valuation u < 1 := by simpa using not_valuation_inv_lt_one_of_mem (inv_ne_zero h0) h
  refine ⟨⟨h, fun ⟨k, e⟩ => ?_, fun f hf H => div_mem_regularSubalgebra ?_⟩, fun m => by simp [a, valuation_eq_one_of_not_lt m b]⟩
  · fin_cases k
    exacts [(b e).elim, (b (a ▸ e)).elim, e]
  · by_cases e : W.valuation u⁻¹ < 1
    · exact valuation_le_of_lt_one (adjoin_inv_eq_top3 hu) o e (H ⟨2, e⟩)
    · rwa [valuation_eq_one_of_not_lt h e, W.valuation_le_one_iff]

open Classical in
theorem valuation_log_differential_ratio (hu : F⟮u⟯ = ⊤) (o : Over F W) (h0 : u ≠ 0) (h1 : u - 1 ≠ 0) {t τ c : K} (ht : D F K t ≠ 0)
    (e : D F K t = τ • D F K u) (hc : c ≠ 0) (H : ∀ s : K, s • D F K t ∈ formsOn2 F (W : Set K) ↔ s / c ∈ W) :
    W.valuation (c / if u ∈ W then u * (u - 1) else u⁻¹) =
      W.valuation (τ * (u * (u - 1)))⁻¹ * max 1 (W.valuation u) := by
  have h2 : τ ≠ 0 := fun h => ht (by rw [e, h, zero_smul])
  split_ifs with h
  · rw [max_eq_left ((W.valuation_le_one_iff _).2 h), ← valuation_mul_eq_one hu o h ht e hc H, ← map_mul]
    congr 1
    field_simp
  · have d := (D F K).leibniz_inv u⁻¹
    rw [inv_inv] at d
    have g := valuation_mul_eq_one (adjoin_inv_eq_top3 hu) o (mem_of_valuation_lt_one3 (valuation_inv_lt_one2 h)) ht (by rw [e, d, ← mul_smul]) hc H
    rw [max_eq_right (not_le.1 (mt (W.valuation_le_one_iff _).1 h)).le, ← map_mul,
      show c / u⁻¹ = -(c * (τ * -u ^ 2) * (1 - u⁻¹) * ((τ * (u * (u - 1)))⁻¹ * u)) by field_simp,
      Valuation.map_neg, map_mul, map_mul, g, W.valuation.map_one_sub_of_lt (valuation_inv_lt_one2 h), one_mul, one_mul]

end ArithmeticCore.SmoothCurveData.MainAssembly.EquivariantFiltrationPair
