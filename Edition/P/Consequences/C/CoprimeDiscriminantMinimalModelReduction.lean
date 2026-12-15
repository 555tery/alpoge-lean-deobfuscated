/- Reading edition
Uses coprimality of the discriminant and c4 to establish global minimality and simplify
the weighted radical before combining the assumed bounds.
-/

module

public import P.Consequences.T.TorsionDescentAndDenominatorInputs

@[expose] public section

namespace ArithmeticResults

open StatementData Real WeierstrassCurve

private lemma rational_integral_of_coprime_multiples {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma globally_minimal_of_coprime_delta_c4 (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : ImportedIsGloballyMinimal W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := rational_integral_of_coprime_multiples (h.pow_right (n := 3)) hΔ.symm hc.symm
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    simp at hk
  have hChangedDisc : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [hChangedDisc, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hKNeZero)

private lemma curve_radical_of_coprime_delta_c4 {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    curveWeightedRadical W = abcRadical W.Δ.natAbs := by
  unfold curveWeightedRadical weightedRadical abcRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have hpDvdDelta : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' hpDvdDelta hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma j_inv_base_change_rat (W : WeierstrassCurve ℤ) :
    jInv2 (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [jInv2, baseChange, map_c₄, map_Δ]

theorem combine_coprime_model_bounds : RationalBoundsImplyLargeImageStep := by
  intro hP hR hG
  obtain ⟨smallCols, hCs⟩ := hR
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  refine ⟨⌈exp (2 * log (max C 1) + 14 * smallCols)⌉₊ + 1,
    fun W p hΔ hcop hN hp hComboSwap13 ↦ ?_⟩
  by_contra hPowLe
  have hDeltaRatNeZero : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have hUpperEstimate := hCs ℚ (W.baseChange ℚ) p hDeltaRatNeZero hp (by omega) hPowLe
  obtain ⟨hMemRadical, hHeight⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← j_inv_base_change_rat] at hMemRadical hHeight
  rw [← curve_radical_of_coprime_delta_c4 hcop] at hMemRadical
  have hSizeAux5 := hC W hΔ (globally_minimal_of_coprime_delta_c4 W hcop)
  set N := curveWeightedRadical W
  set j := jInv2 (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have hSeventh : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast hComboSwap13
    linarith
  have hMPos : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤ max C 1 * (N : ℝ) ^ (6 + 1 / 2 : ℝ) := by
    refine le_trans ?_ (hSizeAux5.trans (by gcongr; exact le_max_left _ _))
    rw [abs_pow]
    exact_mod_cast max_le_max_right _ (le_max_left _ _)
  have hLogM2 := log_le_log hMPos hM
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at hLogM2
  have hB : log N ≤ 2 * log (max C 1) + 14 * smallCols := by
    linarith [mul_le_mul_of_nonneg_right hSeventh hj0]
  have hlt : exp (2 * log (max C 1) + 14 * smallCols) < N := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN
  exact (lt_log_iff_exp_lt (by positivity)).mpr hlt |>.not_ge hB

end ArithmeticResults
