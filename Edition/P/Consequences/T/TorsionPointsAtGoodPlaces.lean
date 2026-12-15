/- Reading edition
Shows that at a place where 6p and the discriminant are units, p‑torsion points of a short
Weierstrass curve are integral, have unit x‑differences, and make the division polynomial
derivative a unit.
-/

module
public import P.Consequences.S.SpecialJInvariantTorsionLifts

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Polynomial
open scoped Classical

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma eq_one_of_mul_eq_one_of_le_one2 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] {a b : Γ}
    (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

private lemma valuation_intCast_le_one4 (n : ℤ) : w.valuation L (n : L) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 L) L) n]
  exact w.valuation_le_one _

private lemma valuations_small_constants_eq_one {p : ℕ} (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L 2 = 1 ∧ w.valuation L 3 = 1 ∧ w.valuation L 6 = 1 ∧ w.valuation L 12 = 1 ∧
      w.valuation L (p : L) = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by simpa using valuation_intCast_le_one4 w 2
  have h3 : w.valuation L 3 ≤ 1 := by simpa using valuation_intCast_le_one4 w 3
  have hp : w.valuation L (p : L) ≤ 1 := by simpa using valuation_intCast_le_one4 w p
  have h6 : w.valuation L 6 = w.valuation L 2 * w.valuation L 3 := by
    rw [← map_mul]; norm_num
  rw [map_mul, h6] at h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 :=
    eq_one_of_mul_eq_one_of_le_one2 (mul_le_one' h2 h3) hp h
  have e2 := eq_one_of_mul_eq_one_of_le_one2 h2 h3 h23
  have e3 := eq_one_of_mul_eq_one_of_le_one2 h3 h2 (by rw [mul_comm]; exact h23)
  have f670928 := eq_one_of_mul_eq_one_of_le_one2 hp (mul_le_one' h2 h3) (by rw [mul_comm]; exact h)
  refine ⟨e2, e3, by rw [h6, e2, e3, one_mul], ?_, f670928⟩
  rw [show (12 : L) = 2 * 2 * 3 by norm_num, map_mul, map_mul, e2, e3, one_mul, one_mul]

omit [NumberField L] in
private lemma exists_affine_coords_of_ne_zero {W : WeierstrassCurve L} (P : W.toAffine.Point) (hP : P ≠ 0) :
    ∃ (x y : L) (h : W.toAffine.Nonsingular x y), P = Affine.Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

omit [NumberField L] in
private lemma eq_or_eq_neg_of_x_eq {W : WeierstrassCurve L} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_affine_coords_of_ne_zero P hP
  obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_affine_coords_of_ne_zero Q hQ
  apply Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
  simp only [Affine.Point.xRep_some] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h]

private lemma torsion_point_coords_integral (hI : TorsionCoordinateValuationBounds) {W : WeierstrassCurve L}
    (hDiscNeZero : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) {p : ℕ} (hp : p.Prime)
    (hSixP : w.valuation L (6 * p : L) = 1) {x y : L} (h : W.toAffine.Nonsingular x y)
    (hP : p • (Affine.Point.some x y h : W.toAffine.Point) = 0) :
    w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuations_small_constants_eq_one w hSixP
  have hb₂ : W.b₂ = 0 := by simp [WeierstrassCurve.b₂, ha₁, ha₂]
  obtain ⟨hx, hy⟩ := hI L W w p x y h hDiscNeZero hp hSixP (hc.trans hΔ.ge) hP
  rw [hb₂, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul, h12, one_mul] at hx
  rw [ha₁, ha₃, zero_mul, add_zero, add_zero, hΔ, map_pow, pow_le_one_iff (by norm_num), map_mul,
    h2, one_mul] at hy
  exact ⟨hx, hy⟩

private lemma torsion_x_diff_valuation_eq_one (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    {W : WeierstrassCurve L} (hDiscNeZero : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (haFour : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (hSixP : w.valuation L (6 * p : L) = 1)
    {x₁ y₁ x₂ y₂ : L} (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hP : p • (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = 0)
    (hQ : p • (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0)
    (hQP : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ Affine.Point.some x₁ y₁ h₁)
    (hQAux28 : (Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) ≠ -Affine.Point.some x₁ y₁ h₁) :
    w.valuation L (x₁ - x₂) = 1 := by
  obtain ⟨h2, -, -, h12, -⟩ := valuations_small_constants_eq_one w hSixP
  obtain ⟨hx₁, hy₁⟩ := torsion_point_coords_integral w hI hDiscNeZero hΔ hc ha₁ ha₂ ha₃ hp hSixP h₁ hP
  obtain ⟨hx₂, hy₂⟩ := torsion_point_coords_integral w hI hDiscNeZero hΔ hc ha₁ ha₂ ha₃ hp hSixP h₂ hQ
  refine le_antisymm ((w.valuation L).map_sub_le hx₁ hx₂) (not_lt.1 fun hlt => ?_)
  have e₁ := (Affine.equation_iff ..).1 h₁.1
  have e₂ := (Affine.equation_iff ..).1 h₂.1
  have key : (y₁ - y₂) * (y₁ + y₂) = (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) := by
    simp only [ha₁, ha₂, ha₃] at e₁ e₂
    linear_combination e₁ - e₂
  have hRest : w.valuation L (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) ≤ 1 := by
    have s1 : w.valuation L (x₁ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₁ 2
    have s2 : w.valuation L (x₁ * x₂) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx₁ hx₂
    have hSumEstimate3 : w.valuation L (x₂ ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx₂ 2
    exact (w.valuation L).map_add_le ((w.valuation L).map_add_le
      ((w.valuation L).map_add_le s1 s2) hSumEstimate3) haFour
  have hUpper : w.valuation L (y₁ - y₂) * w.valuation L (y₁ + y₂) < 1 := by
    rw [← map_mul, key, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hRest) hlt
  have hx12 : w.valuation L ((12 * (x₁ - x₂)) ^ 6) < w.valuation L W.Δ := by
    rw [hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h12, one_mul]; exact hlt
  by_cases hd : w.valuation L (y₁ - y₂) < 1
  · obtain ⟨rfl, rfl⟩ := hIndexJ L W w p x₁ y₁ x₂ y₂ h₁ h₂ hDiscNeZero hp hSixP (hc.trans hΔ.ge) hP hQ hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul]; exact hd)
    exact hQP rfl
  · have hBasicBound : w.valuation L (y₁ - y₂) = 1 :=
      le_antisymm ((w.valuation L).map_sub_le hy₁ hy₂) (not_lt.1 hd)
    rw [hBasicBound, one_mul] at hUpper
    have hneg : W.toAffine.negY x₂ y₂ = -y₂ := by simp [Affine.negY, ha₁, ha₃]
    have hnLeQ2 : p • (-Affine.Point.some x₂ y₂ h₂ : W.toAffine.Point) = 0 := by
      rw [smul_neg, hQ, neg_zero]
    rw [Affine.Point.neg_some] at hnLeQ2
    obtain ⟨rfl, hy⟩ := hIndexJ L W w p x₁ y₁ x₂ (W.toAffine.negY x₂ y₂) h₁ _ hDiscNeZero hp hSixP
      (hc.trans hΔ.ge) hP hnLeQ2 hx12
      (by rw [ha₁, zero_mul, add_zero, hΔ, map_pow, pow_lt_one_iff (by norm_num), map_mul, h2,
        one_mul, hneg, sub_neg_eq_add]; exact hUpper)
    have hPQ : (Affine.Point.some x₁ y₁ h₁ : W.toAffine.Point) = -Affine.Point.some x₁ y₂ h₂ := by
      rw [Affine.Point.neg_some]
      subst hy
      rfl
    exact hQAux28 (by rw [hPQ, neg_neg])


private lemma torsion_xRep_diff_valuation_eq_one (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    {W : WeierstrassCurve L} (hDiscNeZero : W.Δ ≠ 0) (hΔ : w.valuation L W.Δ = 1)
    (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (haFour : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime) (hSixP : w.valuation L (6 * p : L) = 1)
    {P Q : W.toAffine.Point} (hP0 : P ≠ 0) (hQNonneg : Q ≠ 0) (hP : p • P = 0) (hQ : p • Q = 0)
    (hQP : Q ≠ P) (hQAux28 : Q ≠ -P) : w.valuation L (P.xRep 0 - Q.xRep 0) = 1 := by
  obtain ⟨x₁, y₁, h₁, rfl⟩ := exists_affine_coords_of_ne_zero P hP0
  obtain ⟨x₂, y₂, h₂, rfl⟩ := exists_affine_coords_of_ne_zero Q hQNonneg
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
  exact torsion_x_diff_valuation_eq_one w hI hIndexJ hDiscNeZero hΔ hc ha₁ ha₂ ha₃ haFour hp hSixP h₁ h₂ hP hQ hQP hQAux28

private lemma division_poly_derivative_unit_at_torsion (hI : TorsionCoordinateValuationBounds) (hIndexJ : TorsionCoordinateSeparation)
    (hR : OddDivisionPolynomialCriterion) {W : WeierstrassCurve L} (hDiscNeZero : W.Δ ≠ 0)
    (hΔ : w.valuation L W.Δ = 1) (hc : w.valuation L (W.c₄ ^ 3) ≤ 1) (ha₁ : W.a₁ = 0)
    (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (haFour : w.valuation L W.a₄ ≤ 1) {p : ℕ} (hp : p.Prime)
    (hSixP : w.valuation L (6 * p : L) = 1) (h5 : 5 ≤ p) (s : Finset W.toAffine.Point)
    (hs : s.card = p ^ 2) (homogeneous_eq_span_variable_pow : ∀ Q ∈ s, p • Q = 0) {P : W.toAffine.Point} (hP0 : P ≠ 0)
    (hP : p • P = 0) : w.valuation L ((W.preΨ p).derivative.eval (P.xRep 0)) = 1 := by
  obtain ⟨-, -, -, -, hvAux6⟩ := valuations_small_constants_eq_one w hSixP
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : ((p : ℤ) : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpCastNe : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hNotEven : ¬ Even (p : ℤ) := Int.not_even_iff_odd.2 ((Int.odd_coe_nat p).2 hodd)
  have hRoot5 : ∀ Q : W.toAffine.Point, Q ≠ 0 → p • Q = 0 → (W.preΨ p).IsRoot (Q.xRep 0) :=
    fun Q hQNonneg hQ => (hR L W Q p hDiscNeZero hodd hpCastNe hQNonneg).1 hQ
  have hfNeZero2 : W.preΨ p ≠ 0 := W.preΨ_ne_zero hpL
  have hdeg : (W.preΨ p).natDegree = (p ^ 2 - 1) / 2 := by
    rw [W.natDegree_preΨ hpL]
    simp [hNotEven]
  have hlc : (W.preΨ p).leadingCoeff = p := by
    rw [W.leadingCoeff_preΨ hpL]
    simp [hNotEven]
  set t := s.erase 0 with ht
  set xs := t.image (fun Q => Q.xRep 0) with hxs
  have hmem : ∀ a ∈ xs, ∃ Q ∈ t, Q ≠ 0 ∧ p • Q = 0 ∧ Q.xRep 0 = a := by
    intro a ha
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨Q, hQ, Finset.ne_of_mem_erase hQ, homogeneous_eq_span_variable_pow Q (Finset.mem_of_mem_erase hQ), rfl⟩
  have hsub : xs.val ≤ (W.preΨ p).roots := by
    refine (Multiset.le_iff_subset xs.nodup).2 fun a ha => ?_
    obtain ⟨Q, -, hQNonneg, hQ, rfl⟩ := hmem a ha
    exact (mem_roots hfNeZero2).2 (hRoot5 Q hQNonneg hQ)
  have hFiberSum : ∀ b ∈ xs, (t.filter fun Q => Q.xRep 0 = b).card ≤ 2 := by
    intro b hb
    obtain ⟨Q₀, -, hQ0Ne, -, rfl⟩ := hmem b hb
    calc (t.filter fun Q => Q.xRep 0 = Q₀.xRep 0).card ≤ ({Q₀, -Q₀} : Finset _).card := by
          refine Finset.card_le_card fun Q hQ => ?_
          rw [Finset.mem_filter] at hQ
          rcases eq_or_eq_neg_of_x_eq (Finset.ne_of_mem_erase hQ.1) hQ0Ne hQ.2 with h | h <;>
            simp [h]
      _ ≤ 2 := Finset.card_le_two
  have hcard : t.card ≤ 2 * xs.card := Finset.card_le_mul_card_image t 2 hFiberSum
  have htLower : s.card - 1 ≤ t.card := Finset.pred_card_le_card_erase
  have hle : xs.card ≤ (W.preΨ p).natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' _)
  have hCardXs : xs.card = (W.preΨ p).natDegree := by omega
  have heq : (W.preΨ p).roots = xs.val :=
    (Multiset.eq_of_le_of_card_le hsub (by
      change Multiset.card (W.preΨ p).roots ≤ xs.card
      exact (card_roots' _).trans hCardXs.ge)).symm
  have hProdBound : W.preΨ p = C (p : L) * ∏ b ∈ xs, (X - C b) := by
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ p)
      (by rw [heq]; exact hCardXs)
    rw [heq, hlc] at h
    rw [Finset.prod_eq_multiset_prod]
    exact h.symm
  have ha : P.xRep 0 ∈ xs := by
    rw [← Finset.mem_val, ← heq]
    exact (mem_roots hfNeZero2).2 (hRoot5 P hP0 hP)
  have hderiv : (W.preΨ p).derivative.eval (P.xRep 0) =
      p * ∏ b ∈ xs.erase (P.xRep 0), (P.xRep 0 - b) := by
    rw [hProdBound, ← Finset.mul_prod_erase xs (fun b => X - C b) ha]
    simp [derivative_mul, eval_prod]
  rw [hderiv, map_mul, hvAux6, one_mul, map_prod]
  refine Finset.prod_eq_one fun b hb => ?_
  obtain ⟨hba, hb⟩ := Finset.mem_erase.1 hb
  obtain ⟨Q, -, hQNonneg, hQ, rfl⟩ := hmem b hb
  exact torsion_xRep_diff_valuation_eq_one w hI hIndexJ hDiscNeZero hΔ hc ha₁ ha₂ ha₃ haFour hp hSixP hP0 hQNonneg hP hQ
    (fun h => hba (by rw [h])) (fun h => hba (by rw [h, Affine.Point.xRep_neg]))

omit [NumberField L] in
private lemma j_curve_at_zero_coefficients (j₀ : ℤ) :
    (specialJFamily j₀ (0 : L)).a₁ = 0 ∧ (specialJFamily j₀ (0 : L)).a₂ = 0 ∧
      (specialJFamily j₀ (0 : L)).a₃ = 0 ∧
      ((specialJFamily j₀ (0 : L)).a₄ = -27 ∨ (specialJFamily j₀ (0 : L)).a₄ = 0) ∧
      ((specialJFamily j₀ (0 : L)).Δ = 6 ^ 6 * 3 ^ 3 ∨ (specialJFamily j₀ (0 : L)).Δ = -(6 ^ 6 * 3 ^ 3)) ∧
      ((specialJFamily j₀ (0 : L)).c₄ = 1296 ∨ (specialJFamily j₀ (0 : L)).c₄ = 0) := by
  unfold specialJFamily
  split_ifs
  · refine ⟨rfl, rfl, rfl, .inl rfl, .inl ?_, .inl ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]
  · refine ⟨rfl, rfl, rfl, .inr (by simp), .inr ?_, .inr ?_⟩ <;>
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, WeierstrassCurve.c₄]

theorem torsion_x_coords_separated : TorsionSeparationReduction := by
  intro hI hIndexJ hR L _ _ w j₀ p s _ hp h5 hSixP hs homogeneous_eq_span_variable_pow P Q hP hQ hP0
  obtain ⟨ha₁, ha₂, ha₃, haFour, hΔ, hc₄⟩ := j_curve_at_zero_coefficients (L := L) j₀
  obtain ⟨-, h3, h6, -, -⟩ := valuations_small_constants_eq_one w hSixP
  have hDiscNeZero : (specialJFamily j₀ (0 : L)).Δ ≠ 0 := by rcases hΔ with h | h <;> rw [h] <;> norm_num
  have hValDiscNe : w.valuation L (specialJFamily j₀ (0 : L)).Δ = 1 := by
    rcases hΔ with h | h <;> simp [h, map_mul, map_pow, h6, h3]
  have hcSpec : w.valuation L ((specialJFamily j₀ (0 : L)).c₄ ^ 3) ≤ 1 := by
    rcases hc₄ with h | h <;> rw [h]
    · rw [map_pow]; exact pow_le_one' (by simpa using valuation_intCast_le_one4 w 1296) 3
    · simp
  have hValA4 : w.valuation L (specialJFamily j₀ (0 : L)).a₄ ≤ 1 := by
    rcases haFour with h | h <;> rw [h]
    · rw [Valuation.map_neg]; simpa using valuation_intCast_le_one4 w 27
    · simp
  refine ⟨?_, division_poly_derivative_unit_at_torsion w hI hIndexJ hR hDiscNeZero hValDiscNe hcSpec ha₁ ha₂
      ha₃ hValA4 hp hSixP h5 s hs homogeneous_eq_span_variable_pow hP0 hP,
    fun hQNonneg hQP hQAux28 => torsion_xRep_diff_valuation_eq_one w hI hIndexJ hDiscNeZero hValDiscNe hcSpec
        ha₁ ha₂ ha₃ hValA4 hp hSixP hP0 hQNonneg hP hQ
      hQP hQAux28⟩
  obtain ⟨x, y, h, rfl⟩ := exists_affine_coords_of_ne_zero P hP0
  simpa using (torsion_point_coords_integral w hI hDiscNeZero hValDiscNe hcSpec ha₁ ha₂ ha₃ hp hSixP h hP).1

end ArithmeticResults
