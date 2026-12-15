/- Reading edition
Combines an abc-to-Szpiro reduction with explicit parameter identities for δ = 1/(m+1) to
obtain sharp and companion height bounds with explicit constant functions.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma delta_ratio_pos {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma delta_ratio_lt_fifth {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma rearrange_height_inequality {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have hpos : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ hpos] at h
  · rw [add_mul, div_mul_cancel₀ _ hpos.ne'] at h
    nlinarith

private lemma log_abs_discr_nonneg11 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

private lemma jInv_div_ne_zero_one {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (h4 : W.c₄ ≠ 0) (hCSixNeZero2 : W.c₆ ≠ 0) :
    jInv2 W / 1728 ≠ 0 ∧ jInv2 W / 1728 ≠ 1 := by
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  refine ⟨div_ne_zero (div_ne_zero (pow_ne_zero 3 h4) hΔ) h1728, fun h => hCSixNeZero2 ?_⟩
  rw [jInv2, div_div, div_eq_one_iff_eq (mul_ne_zero hΔ h1728)] at h
  have hr := W.c_relation
  have h2 : W.c₆ ^ 2 = 0 := by linear_combination h + hr
  exact pow_eq_zero_iff (by norm_num) |>.mp h2

private lemma naiveHeight_le_of_abc {F : Type} [Field F] [NumberField F] (hN : PointwiseAbcCurveHeightBound)
    (W : WeierstrassCurve F) (hW : W.Δ ≠ 0) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hx : ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + δ / (36 + 5 * δ)) * logarithmicRadical2 x + c) :
    naiveCurveHeight2 W ≤ (6 + δ) * (logTameCond2 W + 9) + (36 + 5 * δ) / 6 * c := by
  have hB : -(1 + δ / (36 + 5 * δ)) * log 2 ≤ c := by
    have h0 : 0 ≤ (1 + δ / (36 + 5 * δ)) * log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    linarith
  apply rearrange_height_inequality hδ
  exact hN F W _ c hW (delta_ratio_pos hδ) (delta_ratio_lt_fifth hδ) hB fun h4 hCSixNeZero2 =>
    hx _ (jInv_div_ne_zero_one W hW h4 hCSixNeZero2).1 (jInv_div_ne_zero_one W hW h4 hCSixNeZero2).2

private lemma szpiroIndex_ratio {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((szpiroIndex2 m : ℝ) + 1) = δ / (36 + 5 * δ) := by
  subst hδ
  unfold szpiroIndex2
  push_cast
  field_simp
  ring

private lemma secondaryParameter_ratio {m : ℕ} {δ : ℝ} (hδ : δ = 1 / ((m : ℝ) + 1)) :
    1 / ((heightIndexShift m : ℝ) + 1) = 12 * δ / (36 + 5 * (12 * δ)) := by
  subst hδ
  unfold heightIndexShift
  push_cast
  field_simp
  ring

private lemma inv_succ_mem_Ioc {m : ℕ} : 0 < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

private lemma log_1729_le : log (1729 : ℝ) ≤ 11 := by
  have h2 : log (1729 : ℝ) ≤ log ((2 : ℝ) ^ 11) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h2
  have := Real.log_two_lt_d9
  push_cast at h2
  linarith

private lemma secondary_sharp_bound (hN : PointwiseAbcCurveHeightBound) (A : ℕ → ℕ → ℕ)
    (hA : ∀ d t : ℕ, FieldInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) :
    FieldNaiveHeightBound (jHeightConstant A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := inv_succ_mem_Ioc (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_abs_discr_nonneg11 F
  set a : ℝ := (A d (szpiroIndex2 m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naiveHeight_le_of_abc hN W hW hδ hc fun x hx0 hx1 => by
    have h1 := hA d (szpiroIndex2 m) F hd x hx0 hx1
    rwa [szpiroIndex_ratio hDeltaDef] at h1
  have hk : (36 + 5 * δ) / 6 * (a * (1 + L)) ≤ 7 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have hArith5 : (6 + δ) * 9 ≤ 84 * (1 + L) := by nlinarith
  unfold jHeightConstant
  push_cast
  nlinarith

private lemma secondary_alt_companion_bound (hN : PointwiseAbcCurveHeightBound) (hF : FaltingsHeightUpperComparison)
    (A : ℕ → ℕ → ℕ) (hA : ∀ d t : ℕ, FieldInequalityAt d (1 / ((t : ℝ) + 1)) (A d t)) :
    FieldFaltingsHeightBound (faltingsFieldConstant A) := by
  intro d m F _ _ hd W hW
  obtain ⟨hδ, hδ1⟩ := inv_succ_mem_Ioc (m := m)
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  set L : ℝ := log |(discr F : ℝ)| with hL
  have hD : 0 ≤ L := log_abs_discr_nonneg11 F
  set a : ℝ := (A d (heightIndexShift m) : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hc : 0 ≤ a * (1 + L) := mul_nonneg ha0 (by linarith)
  have h := naiveHeight_le_of_abc hN W hW (by positivity : 0 < 12 * δ) hc fun x hx0 hx1 => by
    have h1 := hA d (heightIndexShift m) F hd x hx0 hx1
    rwa [secondaryParameter_ratio hDeltaDef] at h1
  have hf := hF F W hW
  have hl := log_1729_le
  have hk : (36 + 5 * (12 * δ)) / 6 * (a * (1 + L)) ≤ 16 * (a * (1 + L)) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have hArith5 : (6 + 12 * δ) * 9 + 11 ≤ 288 * (1 + L) := by nlinarith
  unfold faltingsFieldConstant
  push_cast
  nlinarith

public theorem effective_height_bounds : SecondaryAltOfHeightComparisons := by
  intro hN hF A hA
  exact ⟨secondary_sharp_bound hN A hA, secondary_alt_companion_bound hN hF A hA⟩

end ArithmeticResults
