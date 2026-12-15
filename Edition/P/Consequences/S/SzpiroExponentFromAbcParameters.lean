/- Reading edition
Combines the supplied estimates with an enlarged abc constant and the choice ε = 1/(36m +
41) to obtain the exponent 6 + 1/(m + 1).
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma natural_inequality_mono_constant {ε K K' : ℝ} (h : AbcInequalityAt ε K) (hK : K ≤ K') : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma szpiro_power_exponent_eq (m : ℝ) (hm : 0 ≤ m) :
    6 / (1 - 5 * (1 / (36 * m + 41))) = (36 * m + 41) / (6 * (m + 1)) := by
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  have h3 : 1 - 5 * (1 / (36 * m + 41)) = 36 * (m + 1) / (36 * m + 41) := by
    field_simp
    ring
  rw [h3]
  field_simp
  ring

private lemma szpiro_combined_exponent_eq (m : ℝ) (hm : 0 ≤ m) :
    (1 + 1 / (36 * m + 41)) * (6 / (1 - 5 * (1 / (36 * m + 41)))) = 6 + 1 / (m + 1) := by
  rw [szpiro_power_exponent_eq m hm]
  have h1 : (36 * m + 41) ≠ 0 := by positivity
  have h2 : (m + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem szpiro_bound_of_abc_estimates : ThirdPrimaryOfInvariantInputs := by
  intro hInt hBound10 hScale2 hRepr2 K hK m W hΔ hMin2
  set n : ℕ := szpiroIndex2 m with hn
  set K' : ℝ := ((max (K n) 1 : ℕ) : ℝ) with hK'
  set ε : ℝ := 1 / (36 * (m : ℝ) + 41) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hNEps : 1 / ((n : ℝ) + 1) = ε := by
    rw [hn, hε]
    push_cast [szpiroIndex2]
    ring_nf
  have hK1 : (1 : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_right _ _
  have hKAux2 : ((K n : ℕ) : ℝ) ≤ K' := by
    rw [hK']
    exact_mod_cast le_max_left _ _
  have hParameterBounds3 : AbcInequalityAt ε K' := natural_inequality_mono_constant (hNEps ▸ hK n) hKAux2
  have hε0 : 0 < ε := by positivity
  have hEpsSmall : ε < 1 / 5 := by
    rw [hε, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hW := hRepr2 ε K' hε0 hEpsSmall hK1 hScale2 (hBound10 ε K' hε0 hEpsSmall hK1 (hInt ε K' hParameterBounds3)) W hΔ hMin2
  set a : ℝ := 6 / (1 - 5 * ε) with ha
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hδ
  have hExp : (1 + ε) * a = 6 + δ := szpiro_combined_exponent_eq m hm
  have hPowSeven2 : a ≤ 7 := by
    rw [ha, hε, szpiro_power_exponent_eq m hm, div_le_iff₀ (by positivity)]
    linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hN : (0 : ℝ) ≤ curveWeightedRadical W := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K' := zero_le_one.trans hK1
  have hKBound11 : K' ^ a ≤ K' ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num; exact hPowSeven2)
  have hPowMono3 : (36 : ℝ) ^ (6 + δ) ≤ 36 ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
  have hconst : ((sizeConstant2 K m : ℕ) : ℝ) = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by
    simp only [sizeConstant2, hK', hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hconst]
  calc ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ)
      ≤ ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) := by
        exact_mod_cast max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) (by norm_num))
    _ ≤ 6 ^ 12 * (K' * (36 * (curveWeightedRadical W : ℝ)) ^ (1 + ε)) ^ a := hW
    _ = 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) * (curveWeightedRadical W : ℝ) ^ (6 + δ) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity),
          hExp, Real.mul_rpow (by norm_num) hN]
        ring
    _ ≤ 6 ^ 12 * 36 ^ 7 * K' ^ 7 * (curveWeightedRadical W : ℝ) ^ (6 + δ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN _)
        have h1 : 0 ≤ K' ^ a := Real.rpow_nonneg hK0 _
        have h2 : (0 : ℝ) ≤ 36 ^ (6 + δ) := Real.rpow_nonneg (by norm_num) _
        calc 6 ^ 12 * K' ^ a * 36 ^ (6 + δ) = 6 ^ 12 * (K' ^ a * 36 ^ (6 + δ)) := by ring
          _ ≤ 6 ^ 12 * (K' ^ 7 * 36 ^ 7) := by
            gcongr
          _ = 6 ^ 12 * 36 ^ 7 * K' ^ 7 := by ring

end ArithmeticResults
