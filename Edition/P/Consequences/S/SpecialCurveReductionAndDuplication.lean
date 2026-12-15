/- Reading edition
Develops valuation congruences, division polynomial comparisons and coordinate formulas
for short Weierstrass families specializing at j equal to zero or 1728.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

section NumberFieldBounds5

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma eq_one_of_mul_eq_one_of_le_one3 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_int_cast_le_one2 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuation_nat_cast_le_one2 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using valuation_int_cast_le_one2 w n

private def IntegralCongruent (a b : L) : Prop :=
  w.valuation L a ≤ 1 ∧ w.valuation L b ≤ 1 ∧ w.valuation L (a - b) < 1

private lemma integral_close_refl {a : L} (ha : w.valuation L a ≤ 1) : IntegralCongruent w a a :=
  ⟨ha, ha, by simp⟩

private lemma integral_close_int_cast (n : ℤ) : IntegralCongruent w (n : L) (n : L) :=
  integral_close_refl w (valuation_int_cast_le_one2 w n)

private lemma integral_close_numeral (n : ℕ) [n.AtLeastTwo] : IntegralCongruent w (OfNat.ofNat n : L) (OfNat.ofNat n) :=
  integral_close_refl w (valuation_nat_cast_le_one2 w n)

private lemma IntegralCongruent.add {a b c d : L} (h : IntegralCongruent w a b) (h' : IntegralCongruent w c d) :
    IntegralCongruent w (a + c) (b + d) := by
  refine ⟨(w.valuation L).map_add_le h.1 h'.1, (w.valuation L).map_add_le h.2.1 h'.2.1, ?_⟩
  rw [show a + c - (b + d) = (a - b) + (c - d) by ring]
  exact (w.valuation L).map_add_lt h.2.2 h'.2.2

private lemma IntegralCongruent.neg2 {a b : L} (h : IntegralCongruent w a b) : IntegralCongruent w (-a) (-b) := by
  refine ⟨by simpa using h.1, by simpa using h.2.1, ?_⟩
  rw [show -a - -b = -(a - b) by ring, Valuation.map_neg]
  exact h.2.2

private lemma IntegralCongruent.sub2 {a b c d : L} (h : IntegralCongruent w a b) (h' : IntegralCongruent w c d) :
    IntegralCongruent w (a - c) (b - d) := by
  simpa [sub_eq_add_neg] using h.add w h'.neg2

private lemma IntegralCongruent.mul {a b c d : L} (h : IntegralCongruent w a b) (h' : IntegralCongruent w c d) :
    IntegralCongruent w (a * c) (b * d) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul]; exact mul_le_one' h.1 h'.1
  · rw [map_mul]; exact mul_le_one' h.2.1 h'.2.1
  rw [show a * c - b * d = a * (c - d) + (a - b) * d by ring]
  refine (w.valuation L).map_add_lt ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.1) h'.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' h'.2.1) h.2.2

private lemma IntegralCongruent.pow {a b : L} (h : IntegralCongruent w a b) (n : ℕ) : IntegralCongruent w (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using integral_close_int_cast w 1
  | succ n ih => simpa [pow_succ] using ih.mul w h

private lemma IntegralCongruent.valuation_eq_one {a b : L} (h : IntegralCongruent w a b) (hb : w.valuation L b = 1) :
    w.valuation L a = 1 := by
  rw [show a = b + (a - b) by ring, (w.valuation L).map_add_eq_of_lt_left (hb ▸ h.2.2), hb]

private lemma IntegralCongruent.div2 {a b c d : L} (h : IntegralCongruent w a b) (h' : IntegralCongruent w c d)
    (hd : w.valuation L d = 1) : IntegralCongruent w (a / c) (b / d) := by
  have hc : w.valuation L c = 1 := h'.valuation_eq_one w hd
  have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hc
  have hdNonneg : d ≠ 0 := fun h0 => by simp [h0] at hd
  refine ⟨by rw [map_div₀, hc, div_one]; exact h.1, by rw [map_div₀, hd, div_one]; exact h.2.1, ?_⟩
  rw [show a / c - b / d = ((a - b) * d - b * (c - d)) / (c * d) by field_simp; ring,
    map_div₀, map_mul, hc, hd, mul_one, div_one]
  refine lt_of_le_of_lt ((w.valuation L).map_sub _ _) (max_lt ?_ ?_)
  · rw [map_mul, hd, mul_one]; exact h.2.2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h.2.1) h'.2.2

private lemma IntegralCongruent.sub_valuation_eq_one {a b c d : L} (h : IntegralCongruent w a b) (h' : IntegralCongruent w c d)
    (hBounded3 : w.valuation L (b - d) = 1) : w.valuation L (a - c) = 1 :=
  (h.sub2 w h').valuation_eq_one w hBounded3

private lemma exists_factor_valuation_lt_one (m : Multiset L) (f : L → L)
    (hm : ∀ r ∈ m, w.valuation L (f r) ≤ 1) (h : w.valuation L (m.map f).prod < 1) :
    ∃ r ∈ m, w.valuation L (f r) < 1 := by
  by_contra hc
  push Not at hc
  have : w.valuation L (m.map f).prod = 1 := by
    rw [map_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_one fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact le_antisymm (hm r hr) (hc r hr)
  exact (lt_irrefl _ (this ▸ h))


private def valuationMaximalIdeal : Ideal (w.valuation L).integer where
  carrier := {a | w.valuation L (a : L) < 1}
  add_mem' {a b} ha hb := by
    change w.valuation L ((a : L) + b) < 1
    exact (w.valuation L).map_add_lt ha hb
  zero_mem' := by change w.valuation L (0 : L) < 1; simp
  smul_mem' c a ha := by
    change w.valuation L ((c : L) * a) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Valuation.mem_integer_iff _ _).mp c.2)) ha

private lemma root_valuation_le_one_of_unit_lead (q : (w.valuation L).integer[X])
    (hq : IsUnit q.leadingCoeff) {x : L} (hx : (q.map (w.valuation L).integer.subtype).eval x = 0) :
    w.valuation L x ≤ 1 := by
  obtain ⟨u, hu⟩ := hq
  have hMon : (C (↑u⁻¹ : (w.valuation L).integer) * q).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  have hint : IsIntegral (w.valuation L).integer x := by
    refine ⟨_, hMon, ?_⟩
    rw [eval₂_eq_eval_map, Polynomial.map_mul, eval_mul]
    have : (q.map (algebraMap (w.valuation L).integer L)).eval x = 0 := hx
    rw [this, mul_zero]
  exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hint

end NumberFieldBounds5

section AuxiliaryLemmas10

private lemma map_special_curve {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (j₀ : ℤ)
    (t : R) : (specialJFamily j₀ t).map φ = specialJFamily j₀ (φ t) := by
  unfold specialJFamily
  split_ifs <;> ext <;> simp [map_ofNat]

private lemma special_curve_short_coeffs {K : Type} [CommRing K] (j₀ : ℤ) (t : K) :
    (specialJFamily j₀ t).a₁ = 0 ∧ (specialJFamily j₀ t).a₂ = 0 ∧ (specialJFamily j₀ t).a₃ = 0 := by
  unfold specialJFamily
  split_ifs <;> simp

private lemma special_curve_discriminant_ne_zero {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (t : K)
    (ht : ∀ n : ℕ, 0 < n → t ^ n ≠ 1) : (specialJFamily j₀ t).Δ ≠ 0 := by
  unfold specialJFamily
  split_ifs
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * t } =
        1259712 * (1 - t ^ 2) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 2 (by norm_num)).symm)
  · have e : WeierstrassCurve.Δ { a₁ := (0 : K), a₂ := 0, a₃ := 0, a₄ := -27 * t, a₆ := -54 } =
        -1259712 * (1 - t ^ 3) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (ht 3 (by norm_num)).symm)

private lemma x_rep_of_ne_zero {K : Type} [Field K] {W : WeierstrassCurve K}
    {Q : W.toAffine.Point} (hQ : Q ≠ 0) : Q.xRep = ![Q.xRep 0, 1] := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some x y h => simp [Affine.Point.xRep_some]

private lemma short_curve_double_x_formula {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R : W.toAffine.Point) (hR : R ≠ 0)
    (hDoubleBound2 : R + R ≠ 0) :
    4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆) ≠ 0 ∧
      (R + R).xRep 0 = (R.xRep 0 ^ 4 - 2 * W.a₄ * R.xRep 0 ^ 2 - 8 * W.a₆ * R.xRep 0 + W.a₄ ^ 2) /
        (4 * (R.xRep 0 ^ 3 + W.a₄ * R.xRep 0 + W.a₆)) := by
  cases R with
  | zero => exact absurd rfl hR
  | some x y h =>
    have hy : y ≠ W.toAffine.negY x y := fun hy => hDoubleBound2 (Affine.Point.add_self_of_Y_eq hy)
    have hy0 : y ≠ 0 := by
      intro h0
      apply hy
      simp [Affine.negY, h0, h1, h3]
    have he := (Affine.equation_iff x y).mp h.1
    simp only [h1, h2, h3, zero_mul, add_zero] at he
    refine ⟨?_, ?_⟩
    · simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
      rw [← he]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
    · rw [congrFun (Affine.Point.xRep_add_self_of_Y_ne h hy) 0]
      simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h1, h2, h3]
      congr 1 <;> ring

private lemma short_curve_add_x_via_sub {K : Type} [Field K] (W : WeierstrassCurve K)
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) (R S : W.toAffine.Point) (hR : R ≠ 0)
    (hS : S ≠ 0) (hx : R.xRep 0 ≠ S.xRep 0) :
    (R + S).xRep 0 = (2 * (R.xRep 0 + S.xRep 0) * (R.xRep 0 * S.xRep 0 + W.a₄) + 4 * W.a₆) /
      (R.xRep 0 - S.xRep 0) ^ 2 - (R - S).xRep 0 := by
  cases R with
  | zero => exact absurd rfl hR
  | some x₁ y₁ h₁ =>
  cases S with
  | zero => exact absurd rfl hS
  | some x₂ y₂ h₂ =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx ⊢
    rw [congrFun (Affine.Point.xRep_add_of_X_ne h₁ h₂ hx) 0,
      congrFun (Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx) 0]
    have e₁ := (Affine.equation_iff x₁ y₁).mp h₁.1
    have e₂ := (Affine.equation_iff x₂ y₂).mp h₂.1
    simp only [h1, h2, h3, zero_mul, add_zero, zero_add, Matrix.cons_val_zero] at e₁ e₂ ⊢
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2 * e₁ + 2 * e₂

end AuxiliaryLemmas10

section Reduction

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma pre_psi_eval_close_to_specialization (j₀ : ℤ) {t₀ : L} (ht : w.valuation L t₀ < 1) (n : ℤ)
    {a : L} (ha : w.valuation L a ≤ 1) :
    w.valuation L (((specialJFamily j₀ t₀).preΨ n).eval a -
      ((specialJFamily j₀ (0 : L)).preΨ n).eval a) < 1 := by
  have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
  have ha' : a ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ha
  have hlift : ∀ u : (w.valuation L).integer, ((specialJFamily j₀ (u : L)).preΨ n).eval a =
      ((((specialJFamily j₀ u).preΨ n).eval ⟨a, ha'⟩ : (w.valuation L).integer) : L) := by
    intro u
    rw [show specialJFamily j₀ (u : L) = (specialJFamily j₀ u).map (w.valuation L).integer.subtype from
      (map_special_curve (w.valuation L).integer.subtype j₀ u).symm, map_preΨ, eval_map]
    exact eval₂_at_apply (w.valuation L).integer.subtype ⟨a, ha'⟩
  have hq : ∀ u : (w.valuation L).integer,
      Ideal.Quotient.mk (valuationMaximalIdeal w) (((specialJFamily j₀ u).preΨ n).eval ⟨a, ha'⟩) =
        ((specialJFamily j₀ (Ideal.Quotient.mk (valuationMaximalIdeal w) u)).preΨ n).eval
          (Ideal.Quotient.mk (valuationMaximalIdeal w) ⟨a, ha'⟩) := by
    intro u
    rw [← map_special_curve, map_preΨ, eval_map, eval₂_at_apply]
  have h0 : Ideal.Quotient.mk (valuationMaximalIdeal w) (⟨t₀, ht'⟩ : (w.valuation L).integer) =
      Ideal.Quotient.mk (valuationMaximalIdeal w) 0 := by
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have key := Ideal.Quotient.eq.mp ((hq ⟨t₀, ht'⟩).trans ((congrArg
    (fun u => ((specialJFamily j₀ u).preΨ n).eval (Ideal.Quotient.mk (valuationMaximalIdeal w) ⟨a, ha'⟩)) h0).trans
      (hq 0).symm))
  rw [hlift ⟨t₀, ht'⟩, show (0 : L) = ((0 : (w.valuation L).integer) : L) from rfl, hlift 0]
  exact key

private lemma special_duplication_bezout_identity (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) {a : L}
    (ha : w.valuation L a ≤ 1) :
    ∃ c d : L, w.valuation L c ≤ 1 ∧ w.valuation L d ≤ 1 ∧
      c * (a ^ 4 - 2 * (specialJFamily j₀ (0 : L)).a₄ * a ^ 2 - 8 * (specialJFamily j₀ (0 : L)).a₆ * a +
        (specialJFamily j₀ (0 : L)).a₄ ^ 2) +
      d * (4 * (a ^ 3 + (specialJFamily j₀ (0 : L)).a₄ * a + (specialJFamily j₀ (0 : L)).a₆)) = 104976 := by
  have hc := integral_close_refl w ha
  rcases hj with rfl | rfl
  · refine ⟨4 * a ^ 2, -(a ^ 3 + 486), ((integral_close_numeral w 4).mul w (hc.pow w 2)).1,
      (((hc.pow w 3).add w (integral_close_numeral w 486)).neg2 w).1, ?_⟩
    rw [show specialJFamily (0 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27 * 0, a₆ := -54 } from
      ite_eq_right (by norm_num)]
    dsimp only
    ring
  · refine ⟨4 * (36 - a ^ 2), a ^ 3 + 45 * a,
      ((integral_close_numeral w 4).mul w ((integral_close_numeral w 36).sub2 w (hc.pow w 2))).1,
      ((hc.pow w 3).add w ((integral_close_numeral w 45).mul w hc)).1, ?_⟩
    rw [show specialJFamily (1728 : ℤ) (0 : L) =
        { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := -27, a₆ := -54 * 0 } from
      ite_eq_left rfl]
    dsimp only
    ring

end Reduction

theorem special_curve_reduction_of_inputs : TorsionSpecializationReduction := by
  intro exists_polynomial_data hPairs L _ _ w j₀ t₀ p s P hj hp hFifth hw ht hs homogeneous_eq_span_variable_pow hP
  have : Fact p.Prime := ⟨hp⟩
  have hSixP : w.valuation L 6 * w.valuation L (p : L) = 1 := by rw [← map_mul]; exact hw
  have h6 : w.valuation L 6 ≤ 1 := valuation_nat_cast_le_one2 w 6
  have hp1 : w.valuation L (p : L) = 1 :=
    eq_one_of_mul_eq_one_of_le_one3 (valuation_nat_cast_le_one2 w p) h6 (by rw [mul_comm]; exact hSixP)
  have hT61 : w.valuation L 6 = 1 :=
    eq_one_of_mul_eq_one_of_le_one3 h6 (valuation_nat_cast_le_one2 w p) hSixP
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num]; exact hT61
  have h2 : w.valuation L 2 = 1 := eq_one_of_mul_eq_one_of_le_one3 (valuation_nat_cast_le_one2 w 2)
    (valuation_nat_cast_le_one2 w 3) h23
  have h3 : w.valuation L 3 = 1 := eq_one_of_mul_eq_one_of_le_one3 (valuation_nat_cast_le_one2 w 3)
    (valuation_nat_cast_le_one2 w 2) (by rw [mul_comm]; exact h23)
  have hPowLe : w.valuation L (104976 : L) = 1 := by
    rw [show (104976 : L) = 2 ^ 4 * 3 ^ 8 by norm_num, map_mul, map_pow, map_pow, h2, h3]
    simp
  obtain ⟨hA7, haAux6, haLower2⟩ := special_curve_short_coeffs j₀ t₀
  obtain ⟨hb1, hb2, hBBound⟩ := special_curve_short_coeffs j₀ (0 : L)
  have htLower : ∀ n : ℕ, 0 < n → t₀ ^ n ≠ 1 := fun n hn h => by
    have h' := congrArg (w.valuation L) h
    rw [map_pow, map_one] at h'
    exact (pow_lt_one₀ zero_le ht hn.ne').ne h'
  have hΔ := special_curve_discriminant_ne_zero j₀ t₀ htLower
  have hDiscNeZero := special_curve_discriminant_ne_zero j₀ (0 : L) (fun n hn => by simp [zero_pow hn.ne'])
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htc : IntegralCongruent w t₀ 0 := ⟨ht.le, by simp, by simpa using ht⟩
  have hA : IntegralCongruent w (specialJFamily j₀ t₀).a₄ (specialJFamily j₀ (0 : L)).a₄ := by
    unfold specialJFamily
    split_ifs
    · exact (integral_close_numeral w 27).neg2 w
    · simpa using ((integral_close_numeral w 27).mul w htc).neg2 w
  have hB : IntegralCongruent w (specialJFamily j₀ t₀).a₆ (specialJFamily j₀ (0 : L)).a₆ := by
    unfold specialJFamily
    split_ifs
    · simpa using ((integral_close_numeral w 54).mul w htc).neg2 w
    · exact (integral_close_numeral w 54).neg2 w
  have hIntegral : ∀ R : (specialJFamily j₀ t₀).toAffine.Point, R ≠ 0 → p • R = 0 →
      w.valuation L (R.xRep 0) ≤ 1 := by
    intro R hR hpAux3
    have hRoot5 := (exists_polynomial_data L (specialJFamily j₀ t₀) R p hΔ hodd hpL hR).mp hpAux3
    have ht' : t₀ ∈ (w.valuation L).integer := (Valuation.mem_integer_iff _ _).mpr ht.le
    refine root_valuation_le_one_of_unit_lead w
      ((specialJFamily j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).preΨ p) ?_ ?_
    · have hPlace6 : (((p : ℤ) : (w.valuation L).integer)) ≠ 0 := by
        intro h
        apply hpL
        simpa using congrArg (fun u : (w.valuation L).integer => (u : L)) h
      rw [leadingCoeff_preΨ _ hPlace6,
        ite_eq_right (by simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd)]
      refine (Valuation.integer.integers (w.valuation L)).isUnit_of_one' ?_
      simpa using hp1
    · have e : (specialJFamily j₀ (⟨t₀, ht'⟩ : (w.valuation L).integer)).map
          (w.valuation L).integer.subtype = specialJFamily j₀ t₀ := by
        rw [map_special_curve]; rfl
      rw [← map_preΨ, e]
      exact hRoot5
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  have hpP : p • P = 0 := hP ▸ addOrderOf_nsmul_eq_zero P
  have hRootAux : ∀ Q ∈ s, Q ≠ 0 → ((specialJFamily j₀ (0 : L)).preΨ p).eval (Q.xRep 0) = 0 :=
    fun Q hQ hQNonneg => (exists_polynomial_data L _ Q p hDiscNeZero hodd hpL hQNonneg).mp (homogeneous_eq_span_variable_pow Q hQ)
  have hPsiNonneg : (specialJFamily j₀ (0 : L)).preΨ p ≠ 0 := preΨ_ne_zero _ (by exact_mod_cast hpL)
  have hNotEvenCast : ¬ Even (p : ℤ) := by
    simpa [Int.even_coe_nat] using Nat.not_even_iff_odd.mpr hodd
  have hdeg : ((specialJFamily j₀ (0 : L)).preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [natDegree_preΨ _ (by exact_mod_cast hpL), ite_eq_right hNotEvenCast]
    simp
  have hlc : ((specialJFamily j₀ (0 : L)).preΨ p).leadingCoeff = p := by
    rw [leadingCoeff_preΨ _ (by exact_mod_cast hpL), ite_eq_right hNotEvenCast]
    simp
  have hNotMem22 : (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) ⊆
      ((specialJFamily j₀ (0 : L)).preΨ p).roots.toFinset := by
    intro x hx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hQ
    rw [Multiset.mem_toFinset, mem_roots hPsiNonneg]
    exact hRootAux Q hQ.1 hQ.2
  have hFiberSum : (s.filter (· ≠ 0)).card ≤
      2 * ((s.filter (· ≠ 0)).image (fun Q => Q.xRep 0)).card := by
    apply Finset.card_le_mul_card_image _ 2
    intro x hx
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp hx
    have hQOneAux3 := (Finset.mem_filter.mp hQ₁).2
    calc _ ≤ ({Q₁, -Q₁} : Finset _).card := Finset.card_le_card (by
          intro Q hQ
          simp only [Finset.mem_filter] at hQ
          obtain ⟨⟨_, hQNonneg⟩, hx⟩ := hQ
          have hxr : Q.xRep = Q₁.xRep := by rw [x_rep_of_ne_zero hQNonneg, x_rep_of_ne_zero hQOneAux3, hx]
          rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxr with h | h <;> simp [h])
      _ ≤ 2 := Finset.card_le_two
  have hcard : p ^ 2 - 1 ≤ (s.filter (· ≠ 0)).card := by
    have e1 := Finset.card_filter_add_card_filter_not (s := s) (fun Q => Q ≠ 0)
    have e2 : (s.filter (fun Q => ¬ Q ≠ 0)).card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      rw [ha.2, hb.2])
    omega
  have hr1 := Multiset.toFinset_card_le ((specialJFamily j₀ (0 : L)).preΨ p).roots
  have hR5 := card_roots' ((specialJFamily j₀ (0 : L)).preΨ p)
  have hCube := Finset.card_le_card hNotMem22
  have hroots : Multiset.card ((specialJFamily j₀ (0 : L)).preΨ p).roots =
      ((specialJFamily j₀ (0 : L)).preΨ p).natDegree := by
    rw [hdeg] at hR5 ⊢
    omega
  have hTEq : ((specialJFamily j₀ (0 : L)).preΨ p).roots.toFinset =
      (s.filter (· ≠ 0)).image (fun Q => Q.xRep 0) :=
    (Finset.eq_of_subset_of_card_le hNotMem22 (by rw [hdeg] at hR5; omega)).symm
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C hroots
  have hxP := hIntegral P hP0 hpP
  obtain ⟨P₀, hPZeroMem2, hPZeroNe2, hClosed4⟩ : ∃ Q ∈ s, Q ≠ 0 ∧ w.valuation L (P.xRep 0 - Q.xRep 0) < 1 := by
    have hd := pre_psi_eval_close_to_specialization w j₀ ht (p : ℤ) hxP
    rw [(exists_polynomial_data L (specialJFamily j₀ t₀) P p hΔ hodd hpL hP0).mp hpP, zero_sub, Valuation.map_neg,
      ← hsplit, eval_mul, eval_C, hlc, map_mul, hp1, one_mul, eval_multiset_prod] at hd
    have hmem : ∀ x ∈ ((specialJFamily j₀ (0 : L)).preΨ p).roots,
        ∃ Q ∈ s, Q ≠ 0 ∧ Q.xRep 0 = x := by
      intro x hx
      have hx' : x ∈ ((specialJFamily j₀ (0 : L)).preΨ p).roots.toFinset := Multiset.mem_toFinset.mpr hx
      rw [hTEq] at hx'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hx'
      rw [Finset.mem_filter] at hQ
      exact ⟨Q, hQ.1, hQ.2, rfl⟩
    have hint : ∀ x ∈ ((specialJFamily j₀ (0 : L)).preΨ p).roots, w.valuation L (P.xRep 0 - x) ≤ 1 := by
      intro x hx
      obtain ⟨Q, hQ, hQNonneg, rfl⟩ := hmem x hx
      have hQi := (hPairs L w j₀ p s hj hp hFifth hw hs homogeneous_eq_span_variable_pow Q Q (homogeneous_eq_span_variable_pow Q hQ) (homogeneous_eq_span_variable_pow Q hQ) hQNonneg).1
      exact ((integral_close_refl w hxP).sub2 w (integral_close_refl w hQi)).1
    obtain ⟨x, hx, hxv⟩ := exists_factor_valuation_lt_one w _ (fun x => P.xRep 0 - x) hint
      (by simpa [Multiset.map_map, Function.comp_def] using hd)
    obtain ⟨Q, hQ, hQNonneg, rfl⟩ := hmem x hx
    exact ⟨Q, hQ, hQNonneg, hxv⟩
  have hpSmulPZero := homogeneous_eq_span_variable_pow P₀ hPZeroMem2
  have hPZeroOrder : addOrderOf P₀ = p := addOrderOf_eq_prime hpSmulPZero hPZeroNe2
  refine ⟨P₀, hPZeroOrder, ?_⟩
  have hkReal : ∀ k, 0 < k → k < p → k • P ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (hP ▸ hk)
  have hMulNonzero : ∀ k, 0 < k → k < p → k • P₀ ≠ 0 :=
    fun k h0 hk => nsmul_ne_zero_of_lt_addOrderOf h0.ne' (hPZeroOrder ▸ hk)
  have hkp : ∀ k : ℕ, p • (k • P) = 0 := fun k => by rw [smul_comm, hpP, smul_zero]
  have hpMulAux : ∀ k : ℕ, p • (k • P₀) = 0 := fun k => by rw [smul_comm, hpSmulPZero, smul_zero]
  have hsep := hPairs L w j₀ p s hj hp hFifth hw hs homogeneous_eq_span_variable_pow
  have hxi : ∀ k, 0 < k → k < p → w.valuation L ((k • P).xRep 0) ≤ 1 :=
    fun k h0 hk => hIntegral _ (hkReal k h0 hk) (hkp k)
  have hyi : ∀ k, 0 < k → k < p → w.valuation L ((k • P₀).xRep 0) ≤ 1 :=
    fun k h0 hk => (hsep _ _ (hpMulAux k) hpSmulPZero (hMulNonzero k h0 hk)).1
  have hc1 : IntegralCongruent w (P.xRep 0) (P₀.xRep 0) :=
    ⟨hxP, (hsep _ _ hpSmulPZero hpSmulPZero hPZeroNe2).1, hClosed4⟩
  have hFixTwoP : P + P ≠ 0 := by rw [← two_nsmul]; exact hkReal 2 (by norm_num) (by omega)
  have hDoubleNe2 : P₀ + P₀ ≠ 0 := by rw [← two_nsmul]; exact hMulNonzero 2 (by norm_num) (by omega)
  have hx2 := short_curve_double_x_formula (specialJFamily j₀ t₀) hA7 haAux6 haLower2 P hP0 hFixTwoP
  have hy2 := short_curve_double_x_formula (specialJFamily j₀ (0 : L)) hb1 hb2 hBBound P₀ hPZeroNe2 hDoubleNe2
  have hD0 : w.valuation L (4 * (P₀.xRep 0 ^ 3 + (specialJFamily j₀ (0 : L)).a₄ * P₀.xRep 0 +
      (specialJFamily j₀ (0 : L)).a₆)) = 1 := by
    have hNondeg4 := ((integral_close_numeral w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)).2.1
    refine le_antisymm hNondeg4 (not_lt.mp fun hlt => ?_)
    have hDoubleXIntegral : w.valuation L ((P₀ + P₀).xRep 0) ≤ 1 := by
      rw [← two_nsmul]; exact hyi 2 (by norm_num) (by omega)
    have hN : w.valuation L (P₀.xRep 0 ^ 4 - 2 * (specialJFamily j₀ (0 : L)).a₄ * P₀.xRep 0 ^ 2 -
        8 * (specialJFamily j₀ (0 : L)).a₆ * P₀.xRep 0 + (specialJFamily j₀ (0 : L)).a₄ ^ 2) < 1 := by
      rw [eq_div_iff hy2.1] at hy2
      rw [← hy2.2, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hDoubleXIntegral) hlt
    obtain ⟨c, d, hc, hd, hcd⟩ := special_duplication_bezout_identity w j₀ hj hc1.2.1
    have : w.valuation L (104976 : L) < 1 := by
      rw [← hcd]
      refine (w.valuation L).map_add_lt ?_ ?_
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hN
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hd) hlt
    rw [hPowLe] at this
    exact lt_irrefl _ this
  have hcBound3 : IntegralCongruent w ((2 • P).xRep 0) ((2 • P₀).xRep 0) := by
    rw [two_nsmul, two_nsmul, hx2.2, hy2.2]
    refine IntegralCongruent.div2 w ?_ ?_ hD0
    · exact ((((hc1.pow w 4).sub2 w (((integral_close_numeral w 2).mul w hA).mul w (hc1.pow w 2))).sub2 w
        (((integral_close_numeral w 8).mul w hB).mul w hc1)).add w (hA.pow w 2))
    · exact (integral_close_numeral w 4).mul w (((hc1.pow w 3).add w (hA.mul w hc1)).add w hB)
  have hStep17 : ∀ m, 1 ≤ m → m + 2 < p → IntegralCongruent w ((m • P).xRep 0) ((m • P₀).xRep 0) →
      IntegralCongruent w (((m + 1) • P).xRep 0) (((m + 1) • P₀).xRep 0) →
      IntegralCongruent w (((m + 2) • P).xRep 0) (((m + 2) • P₀).xRep 0) := by
    intro m hm hmp hExpFactor hSubOneLeOne
    have hne1 : P₀ ≠ (m + 1) • P₀ := by
      intro h
      have h' : 1 • P₀ = (m + 1) • P₀ := by rw [one_nsmul]; exact h
      rw [nsmul_eq_nsmul_iff_modEq, hPZeroOrder] at h'
      unfold Nat.ModEq at h'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
      omega
    have hne2 : P₀ ≠ -((m + 1) • P₀) := by
      intro h
      have h' : (m + 2) • P₀ = 0 := by
        rw [show m + 2 = (m + 1) + 1 from rfl, succ_nsmul', eq_neg_iff_add_eq_zero.mp h]
      have := Nat.le_of_dvd (by omega) (hPZeroOrder ▸ addOrderOf_dvd_of_nsmul_eq_zero h')
      omega
    have hu : w.valuation L (((m + 1) • P₀).xRep 0 - P₀.xRep 0) = 1 :=
      (hsep _ _ (hpMulAux (m + 1)) hpSmulPZero (hMulNonzero (m + 1) (by omega) (by omega))).2.2 hPZeroNe2 hne1 hne2
    have hu' : w.valuation L (((m + 1) • P).xRep 0 - P.xRep 0) = 1 :=
      hSubOneLeOne.sub_valuation_eq_one w hc1 hu
    have hNonzero : ((m + 1) • P).xRep 0 ≠ P.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu'; exact zero_ne_one hu'
    have hNeZero : ((m + 1) • P₀).xRep 0 ≠ P₀.xRep 0 := fun h => by
      rw [h, sub_self, map_zero] at hu; exact zero_ne_one hu
    have e1 : (m + 1) • P + P = (m + 2) • P := (succ_nsmul P (m + 1)).symm
    have e2 : (m + 1) • P - P = m • P := by rw [succ_nsmul, add_sub_cancel_right]
    have e1_2 : (m + 1) • P₀ + P₀ = (m + 2) • P₀ := (succ_nsmul P₀ (m + 1)).symm
    have hGramEq2 : (m + 1) • P₀ - P₀ = m • P₀ := by rw [succ_nsmul, add_sub_cancel_right]
    have hs1 := short_curve_add_x_via_sub (specialJFamily j₀ t₀) hA7 haAux6 haLower2 ((m + 1) • P) P
      (hkReal (m + 1) (by omega) (by omega)) hP0 hNonzero
    have hs0 := short_curve_add_x_via_sub (specialJFamily j₀ (0 : L)) hb1 hb2 hBBound ((m + 1) • P₀) P₀
      (hMulNonzero (m + 1) (by omega) (by omega)) hPZeroNe2 hNeZero
    rw [e1, e2] at hs1
    rw [e1_2, hGramEq2] at hs0
    rw [hs1, hs0]
    refine IntegralCongruent.sub2 w (IntegralCongruent.div2 w ?_ ((hSubOneLeOne.sub2 w hc1).pow w 2) (by rw [map_pow, hu, one_pow]))
      hExpFactor
    exact (((integral_close_numeral w 2).mul w (hSubOneLeOne.add w hc1)).mul w ((hSubOneLeOne.mul w hc1).add w hA)).add w
      ((integral_close_numeral w 4).mul w hB)
  have hind : ∀ n, n + 2 < p → IntegralCongruent w (((n + 1) • P).xRep 0) (((n + 1) • P₀).xRep 0) ∧
      IntegralCongruent w (((n + 2) • P).xRep 0) (((n + 2) • P₀).xRep 0) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using hc1, by simpa using hcBound3⟩
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      refine ⟨h2, ?_⟩
      have := hStep17 (n + 1) (by omega) (by omega) h1 h2
      rwa [show n + 1 + 2 = n + 1 + 1 + 1 by rfl] at this ⊢
  intro k hkCast hKpLeTwo
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    simpa using hc1.2.2
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact (hind n hKpLeTwo).2.2.2

end ArithmeticResults
