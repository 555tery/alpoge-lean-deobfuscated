/- Reading edition
Derives a Szpiro type bound with exponent 6+1/(m+1) from abc with exponent 1+ε, by
choosing ε = δ/(36+5δ) and inverting a real power inequality.
-/

module
public import P.Consequences.E.ExplicitAbcCorollaryDependencies

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private lemma abc_mono_constant {ε K K' : ℝ} (h : AbcInequalityAt ε K) (hK : K ≤ K') : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma one_sub_five_eps_eq {δ : ℝ} (hδ : 0 < δ) :
    1 - 5 * (δ / (36 + 5 * δ)) = 36 / (36 + 5 * δ) := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  field_simp
  ring

private lemma rescaled_factor_eq_six_add_delta {δ : ℝ} (hδ : 0 < δ) :
    (1 + δ / (36 + 5 * δ)) * ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ = 6 + δ := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp
    ring
  rw [one_sub_five_eps_eq hδ, h2]
  field_simp
  ring

private lemma inv_exponent_le_seven {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ 7 := by
  have hd : (36 + 5 * δ) ≠ 0 := by positivity
  have h2 : (36 / (36 + 5 * δ) / 6)⁻¹ = (36 + 5 * δ) / 6 := by
    field_simp
    norm_num
  rw [one_sub_five_eps_eq hδ, h2]
  linarith

private lemma le_of_rpow_le_mul_rpow {M K N a b : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (ha : 0 < a)
    (h : M ^ a ≤ K * N ^ b) : M ≤ K ^ a⁻¹ * N ^ (b * a⁻¹) := by
  have hNbNonneg : 0 ≤ N ^ b := rpow_nonneg hN b
  have hMaPos : 0 < M ^ a := rpow_pos_of_pos hM a
  have hK : 0 ≤ K := by
    by_contra hK
    nlinarith [not_le.mp hK]
  calc M = (M ^ a) ^ a⁻¹ := (rpow_rpow_inv hM.le ha.ne').symm
    _ ≤ (K * N ^ b) ^ a⁻¹ := rpow_le_rpow hMaPos.le h (inv_nonneg.mpr ha.le)
    _ = K ^ a⁻¹ * N ^ (b * a⁻¹) := by rw [mul_rpow hK hNbNonneg, ← rpow_mul hN]

private lemma shifted_index_eq (m : ℕ) :
    (1 : ℝ) / ((szpiroIndex2 m : ℝ) + 1) =
      1 / ((m : ℝ) + 1) / (36 + 5 * (1 / ((m : ℝ) + 1))) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [szpiroIndex2]
  push_cast
  field_simp
  ring

theorem abc_implies_szpiro_bound : SecondPrimaryOfRadicalInputs := by
  intro hInt hApprox K hK m x y hxy hReductionBound
  have hε := shifted_index_eq m
  set δ : ℝ := 1 / ((m : ℝ) + 1) with hDeltaDef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hDeltaDef, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  set K' : ℝ := ((max (K (szpiroIndex2 m)) 1 : ℕ) : ℝ) with hKPrimeDef
  have hOneLeK : 1 ≤ K' := by
    rw [hKPrimeDef]
    exact_mod_cast le_max_right _ _
  have hPropK : AbcInequalityAt (δ / (36 + 5 * δ)) K' := by
    rw [← hε]
    exact abc_mono_constant (hK _) (by rw [hKPrimeDef]; exact_mod_cast le_max_left _ _)
  have hε0 : 0 < δ / (36 + 5 * δ) := by positivity
  have hRatioLt : δ / (36 + 5 * δ) < 1 / 5 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hApplied := hApprox _ _ hε0 hRatioLt hOneLeK (hInt _ _ hPropK) x y hxy hReductionBound
  have hM : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) :=
    Int.cast_pos.mpr ((abs_pos.mpr (sub_ne_zero.mpr hxy)).trans_le (le_max_right _ _))
  have ha : 0 < (1 - 5 * (δ / (36 + 5 * δ))) / 6 := by linarith
  have h := le_of_rpow_le_mul_rpow hM (Nat.cast_nonneg _) ha hApplied
  rw [rescaled_factor_eq_six_add_delta hδ] at h
  refine h.trans ?_
  have hPowLe : K' ^ ((1 - 5 * (δ / (36 + 5 * δ))) / 6)⁻¹ ≤ K' ^ ((7 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le hOneLeK (by exact_mod_cast inv_exponent_le_seven hδ hδ1)
  rw [rpow_natCast] at hPowLe
  rw [szpiroConstant, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right hPowLe (rpow_nonneg (Nat.cast_nonneg _) _)

end ArithmeticResults
