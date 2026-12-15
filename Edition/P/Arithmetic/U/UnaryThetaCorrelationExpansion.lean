/- Reading edition
Expands twisted correlations of unary theta components into absolutely convergent double
sums and reindexes them to obtain explicit Gaussian factors and complex phases.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane ArithmeticResults
open scoped Classical

namespace UnaryThetaCorrelationFormula

noncomputable def term (p : ℕ) (τ : ℍ) (m : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))

lemma summable_norm_term (p : ℕ) [Fact p.Prime] (τ : ℍ) : Summable fun m : ℤ => ‖term p τ m‖ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : ∀ m : ℤ, term p τ m =
      jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    intro m
    simp only [term, jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  have hs : Summable fun m : ℤ => jacobiTheta₂_term m 0 (((1 / (24 * p) : ℝ) : ℂ) * τ) := by
    rw [summable_jacobiTheta₂_term_iff, Complex.im_ofReal_mul, coe_im]
    exact mul_pos (by positivity) τ.im_pos
  simp_rw [key]
  exact summable_norm_iff.mpr hs

noncomputable def residueClassTerm (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) (m : ℤ) : ℂ :=
  if (m : ZMod 48) = c ∧ (m : ZMod p) = x then term p τ m else 0

lemma unary_theta_component_eq_tsum (p : ℕ) (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    unaryThetaComponent c τ x = ∑' m : ℤ, residueClassTerm p c τ x m := rfl

lemma summable_norm_graded_piece (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (x : ZMod p) :
    Summable fun m : ℤ => ‖residueClassTerm p c τ x m‖ :=
  (summable_norm_term p τ).of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun m => by unfold residueClassTerm; split_ifs <;> simp)

noncomputable def correlationSummand (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p)
    (z : ℤ × ℤ) : ℂ :=
  if (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a then
    term p τ z.1 * starRingEnd ℂ (term p τ z.2) * scaledAddChar (-((z.1 : ZMod p) + (z.2 : ZMod p)) * b)
  else 0

lemma norm_scaled_add_char (p : ℕ) [Fact p.Prime] (t : ZMod p) : ‖scaledAddChar t‖ = 1 := by
  simp [scaledAddChar, ZMod.stdAddChar_apply]

lemma twisted_theta_product_eq_tsum (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    unaryThetaComponent c τ (x + a) * starRingEnd ℂ (unaryThetaComponent c τ x) * scaledAddChar (-(2 * x + a) * b) =
      ∑' z : ℤ × ℤ, residueClassTerm p c τ (x + a) z.1 * starRingEnd ℂ (residueClassTerm p c τ x z.2) *
        scaledAddChar (-(2 * x + a) * b) := by
  have h1 := summable_norm_graded_piece p c τ (x + a)
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (residueClassTerm p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using summable_norm_graded_piece p c τ x
  rw [unary_theta_component_eq_tsum, unary_theta_component_eq_tsum, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm h1 h2,
    tsum_mul_right]

lemma summable_twisted_piece_product (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b x : ZMod p) :
    Summable fun z : ℤ × ℤ => residueClassTerm p c τ (x + a) z.1 * starRingEnd ℂ (residueClassTerm p c τ x z.2) *
      scaledAddChar (-(2 * x + a) * b) := by
  have h2 : Summable fun m : ℤ => ‖starRingEnd ℂ (residueClassTerm p c τ x m)‖ := by
    simpa only [Complex.norm_conj] using summable_norm_graded_piece p c τ x
  exact (summable_mul_of_summable_norm (summable_norm_graded_piece p c τ (x + a)) h2).mul_right _

lemma sum_twisted_pieces_eq_pair_term (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (z : ℤ × ℤ) :
    ∑ x : ZMod p, residueClassTerm p c τ (x + a) z.1 * starRingEnd ℂ (residueClassTerm p c τ x z.2) *
      scaledAddChar (-(2 * x + a) * b) = correlationSummand p c τ a b z := by
  rw [Finset.sum_eq_single (z.2 : ZMod p)]
  · have e : (z.1 : ZMod p) = (z.2 : ZMod p) + a ↔ (z.1 : ZMod p) - (z.2 : ZMod p) = a := sub_eq_iff_eq_add'.symm
    by_cases h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
    · obtain ⟨h1, h2, h3⟩ := h
      have hw : -(2 * (z.2 : ZMod p) + a) * b = -((z.1 : ZMod p) + (z.2 : ZMod p)) * b := by
        rw [← h3]; ring
      rw [hw]
      simp [residueClassTerm, correlationSummand, h1, h2, h3, e]
    · simp only [correlationSummand, h, ↓reduceIte]
      simp only [residueClassTerm, and_true, e]
      by_cases h1 : (z.1 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a
      · have h2 : (z.2 : ZMod 48) ≠ c := fun h2 => h ⟨h1.1, h2, h1.2⟩
        simp [h2]
      · simp [h1]
  · intro x _ hx
    simp [residueClassTerm, Ne.symm hx]
  · simp

noncomputable def congruentPairParam (c : ZMod 48) (k : ℤ × ℤ) : ℤ × ℤ :=
  ((c.val : ℤ) + 48 * k.2 + 48 * k.1, (c.val : ℤ) + 48 * k.2)

lemma pair_reindex_injective (c : ZMod 48) : Function.Injective (congruentPairParam c) := by
  intro k l h
  simp only [congruentPairParam, Prod.ext_iff] at h
  ext <;> omega

lemma exists_eq_val_add_mul_forty_eight {m : ℤ} {c : ZMod 48} (h : (m : ZMod 48) = c) :
    ∃ s : ℤ, m = c.val + 48 * s := by
  have h0 : ((m - c.val : ℤ) : ZMod 48) = 0 := by
    push_cast
    rw [h, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 48).mp h0
  exact ⟨s, by push_cast at hs; linarith⟩

lemma pair_term_support_subset_range (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Function.support (correlationSummand p c τ a b) ⊆ Set.range (congruentPairParam c) := by
  intro z hz
  have h : (z.1 : ZMod 48) = c ∧ (z.2 : ZMod 48) = c ∧ (z.1 : ZMod p) - (z.2 : ZMod p) = a := by
    by_contra h
    exact hz (by simp only [correlationSummand, h, ↓reduceIte])
  obtain ⟨s, hs⟩ := exists_eq_val_add_mul_forty_eight h.1
  obtain ⟨t, ht⟩ := exists_eq_val_add_mul_forty_eight h.2.1
  exact ⟨(s - t, t), Prod.ext (by simp only [congruentPairParam]; linarith) (by simp only [congruentPairParam]; linarith)⟩

lemma summable_correlation_summand (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) :
    Summable (correlationSummand p c τ a b) := by
  refine Summable.of_norm_bounded
    (Summable.mul_norm (summable_norm_term p τ) (summable_norm_term p τ)) fun z => ?_
  unfold correlationSummand
  split_ifs
  · simp [norm_scaled_add_char]
  · simp only [norm_zero]
    positivity

lemma scaled_phase_neg_mul_eq_exp (p : ℕ) [Fact p.Prime] (u : ℤ) (b : ZMod p) :
    scaledAddChar (-(u : ZMod p) * b) =
      Complex.exp (((-u : ℤ) : ℂ) * (2 * π * Complex.I * ((48 : ZMod p)⁻¹ * b).val / p)) := by
  have e : (48 : ZMod p)⁻¹ * (-(u : ZMod p) * b) = (-u) • ((48 : ZMod p)⁻¹ * b) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [scaledAddChar, e, AddChar.map_zsmul_eq_zpow, ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    Complex.exp_int_mul]

lemma pair_term_reindex_eq_gaussian (p : ℕ) [Fact p.Prime] (c : ZMod 48) (τ : ℍ) (a b : ZMod p) (d j : ℤ) :
    correlationSummand p c τ a b (congruentPairParam c (d, j)) =
      if ((48 * d : ℤ) : ZMod p) = a then
        (exp (-(48 * π * τ.im * d ^ 2 / p)) *
          exp (-(π * τ.im * ((2 * c.val : ℝ) + 48 * d + 96 * j) ^ 2 / (48 * p))) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((2 * c.val : ℝ) + 48 * d + 96 * j) *
            (τ.re * d / p - ((48 : ZMod p)⁻¹ * b).val / p))
      else 0 := by
  have hLarge2 : (48 : ZMod 48) = 0 := rfl
  have h1 : (((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod 48) = c := by
    push_cast; rw [hLarge2, ZMod.natCast_zmod_val]; ring
  have h2 : (((c.val : ℤ) + 48 * j : ℤ) : ZMod 48) = c := by
    push_cast; rw [hLarge2, ZMod.natCast_zmod_val]; ring
  have h3 : ((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) - (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = ((48 * d : ℤ) : ZMod p) := by push_cast; ring
  have hu : -((((c.val : ℤ) + 48 * j + 48 * d : ℤ) : ZMod p) + (((c.val : ℤ) + 48 * j : ℤ) : ZMod p))
      = -(((2 * c.val + 48 * d + 96 * j : ℤ)) : ZMod p) := by push_cast; ring
  simp only [correlationSummand, congruentPairParam, h1, h2, h3, true_and]
  split_ifs
  · rw [hu, scaled_phase_neg_mul_eq_exp, term, term, ← Complex.exp_conj, ← Complex.exp_add,
      ← Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    have hτ : (τ : ℂ) = τ.re + τ.im * Complex.I := by
      rw [← coe_re, ← coe_im, Complex.re_add_im]
    simp only [map_div₀, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat, map_add, hτ]
    push_cast
    linear_combination (2 * π * τ.im * ((((c.val : ℂ) + 48 * j + 48 * d) ^ 2 +
      ((c.val : ℂ) + 48 * j) ^ 2)) / (48 * p)) * Complex.I_sq
  · rfl

end UnaryThetaCorrelationFormula

open UnaryThetaCorrelationFormula in
theorem unary_theta_correlation_expansion : UnaryThetaCorrelationFormula := by
  intro p _ c τ a b _
  have hs : ∀ x : ZMod p, Summable fun z : ℤ × ℤ => residueClassTerm p c τ (x + a) z.1 *
      starRingEnd ℂ (residueClassTerm p c τ x z.2) * scaledAddChar (-(2 * x + a) * b) :=
    summable_twisted_piece_product p c τ a b
  rw [ambiguityFunction, Finset.sum_congr rfl fun x _ => twisted_theta_product_eq_tsum p c τ a b x,
    ← Summable.tsum_finsetSum fun x _ => hs x, tsum_congr (sum_twisted_pieces_eq_pair_term p c τ a b),
    ← (pair_reindex_injective c).tsum_eq (pair_term_support_subset_range p c τ a b),
    Summable.tsum_prod (f := fun k => correlationSummand p c τ a b (congruentPairParam c k))
        ((summable_correlation_summand p c τ a b).comp_injective (pair_reindex_injective c))]
  exact tsum_congr fun d => tsum_congr fun j => pair_term_reindex_eq_gaussian p c τ a b d j

end ArithmeticCore.ExtendedVars.RationalPlaces
