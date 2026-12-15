/- Reading edition
Derives two conditional bounds from an explicit constant hypothesis, using separate
auxiliary assumptions for the binary and unary bound functions.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.Z.ZeroSumProximityAndBoundDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem binary_bound_of_explicit_constant {A : ℕ → ℕ → ℕ → ℕ} (hN : UniformZeroSumRadicalBound A) (hU : UnitEquationHeightRadicalReduction)
    (h1 : SingleTermUnitEquationHeightBound) (hB : FormHeightAndSupNormLowerBounds) (hDivAux : listHeightAndLogBounds) : UnitEquationHeightBounds (unitEquationBoundConstant A) := by
  intro n d K _ _ hd T a x hx hsum hNormV
  obtain ⟨hNonneg, hAD⟩ := hB.1 K n a
  obtain ⟨_, _, hNBound, _⟩ := hDivAux K n 0 (fun _ => 0) T
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hBasicBound : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hcast : (unitEquationBoundConstant A n d : ℝ) =
      (A n d 0 : ℝ) + ((n.choose 2 : ℝ) + 1) * (2 * n + 1) + n + 1 := by
    simp only [unitEquationBoundConstant]; push_cast; ring
  rw [hcast]
  have hANonneg2 : (0 : ℝ) ≤ A n d 0 := Nat.cast_nonneg _
  have hNonneg6 : (0 : ℝ) ≤ n.choose 2 := Nat.cast_nonneg _
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  match n, a, x, hx, hsum, hNormV, hNonneg, hAD, hcast, hANonneg2, hNonneg6, hnNonneg with
  | 0, a, x, _, hsum, _, _, _, _, _, _, _ => simp at hsum
  | 1, a, x, _, hsum, _, hNonneg, _, _, hANonneg2, hNonneg6, hnNonneg =>
    have hBase4 := h1 K a x (by simpa using hsum)
    have hpos : 0 ≤ formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T) := by positivity
    have hCoeffBound : (1 : ℝ) ≤ (A 1 d 0 : ℝ) + ((Nat.choose 1 2 : ℕ) + 1) * (2 * ((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) + 1 := by
      push_cast; nlinarith
    have := mul_le_mul_of_nonneg_right hCoeffBound (by positivity : (0 : ℝ) ≤ 1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T))
    nlinarith
  | m + 2, a, x, hx, hsum, hNormV, hNonneg, _, _, hANonneg2, hNonneg6, hnNonneg =>
    obtain ⟨witnessN, hN1, hxLe⟩ := hU K (m + 2) T a x hx hsum hNormV
    have hs : ∑ i, augmentedUnitEquation a x i = 0 := by
      rw [Fin.sum_univ_succ]; simp only [augmentedUnitEquation, Fin.cons_zero, Fin.cons_succ]; rw [hsum]; ring
    have key := hN (m + 2) d 0 (by omega) K hd (augmentedUnitEquation a x) hs witnessN
    simp only [Nat.cast_zero, zero_add, div_one] at key
    have hOneLeN3 : Real.log (placesNormProduct T) / (Module.finrank ℚ K : ℝ) ≤ Real.log (placesNormProduct T) := div_le_self hNBound hBasicBound
    have hc0 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by positivity
    have hMBound : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : logRadical2 (augmentedUnitEquation a x) ≤ Real.log (placesNormProduct T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight2 a := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hc0
    have hProductAux4 : Real.log (placesNormProduct T) + 2 * ((m + 2 : ℕ) : ℝ) * formHeight2 a ≤ (2 * ((m + 2 : ℕ) : ℝ) + 1) *
        (1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)) := by
      nlinarith [mul_nonneg hMBound hD0, mul_nonneg hMBound hNBound]
    have one_le_I_two := mul_le_mul_of_nonneg_left hProductAux4 hc0
    have alpha_add_three_le_two_pow_I_two : (A (m + 2) d 0 : ℝ) * (1 + Real.log |(discr K : ℝ)|) ≤
        (A (m + 2) d 0 : ℝ) * (1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hANonneg2
    have one_le_second_constant : ((m + 2 : ℕ) : ℝ) * formHeight2 a ≤
        ((m + 2 : ℕ) : ℝ) * (1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T)) :=
      mul_le_mul_of_nonneg_left (by linarith) hMBound
    have hS0 : 0 ≤ 1 + formHeight2 a + Real.log |(discr K : ℝ)| + Real.log (placesNormProduct T) := by linarith
    linarith

theorem unary_bound_of_explicit_constant {A : ℕ → ℕ → ℕ → ℕ} (hN : UniformZeroSumRadicalBound A) (hDataZ : PrimitiveIntegerHeightRadicalBounds)
    (h2 : PrimitivePairAndDiscriminantFacts) : ZeroSumRadicalBounds (integerRadicalBoundConstant A) := by
  intro n a hsum hgcd hNormV i
  have hOneLeRad : ∀ m : ℕ, (1 : ℝ) ≤ 2 * (primeRadical m : ℝ) → (1 : ℝ) ≤ (2 * (primeRadical m : ℝ)) ^ integerRadicalBoundConstant A n :=
    fun m h => one_le_pow₀ h
  match n, a, hsum, hgcd, hNormV, i with
  | 0, a, hsum, hgcd, _, _ =>
    exfalso
    have h0 : a 0 = 0 := by simpa using hsum
    have : Finset.univ.gcd a = 0 := Finset.gcd_eq_zero_iff.mpr (by intro j _; fin_cases j; exact h0)
    rw [this] at hgcd; exact zero_ne_one hgcd
  | 1, a, hsum, hgcd, hNormV, i =>
    have hNonzero : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hNormV {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨_, hR, _⟩ := hDataZ 1 a hgcd hNonzero
    have hPair2 : a 0 + a 1 = 0 := by simpa [Fin.sum_univ_two] using hsum
    have hi := h2.1 a hPair2 hgcd i
    have : |(a i : ℝ)| = 1 := by exact_mod_cast hi
    rw [this]
    exact hOneLeRad _ (by linarith)
  | m + 2, a, hsum, hgcd, hNormV, i =>
    have hNonzero : ∀ j, a j ≠ 0 := by
      intro j hj
      have := hNormV {j} (Finset.singleton_nonempty j) (by
        intro h; have := congrArg Finset.card h; simp at this)
      simp [hj] at this
    obtain ⟨hH, hU, hR, hle⟩ := hDataZ (m + 2) a hgcd hNonzero
    have hSumQ : ∑ j, (a j : ℚ) = 0 := by exact_mod_cast hsum
    have hRatNondegenerate : NoVanishingSubsum (fun j => (a j : ℚ)) := by
      intro I hI hIndicator2 h
      apply hNormV I hI hIndicator2
      simp only at h
      exact_mod_cast h
    have key := hN (m + 2) 1 0 (by omega) ℚ (Module.finrank_self ℚ) (fun j => (a j : ℚ)) hSumQ hRatNondegenerate
    rw [hH, h2.2] at key
    push_cast at key
    have hai : (1 : ℝ) ≤ |(a i : ℝ)| := by exact_mod_cast Int.one_le_abs (hNonzero i)
    have hHalfLeLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hRadPos2 : (0 : ℝ) < primeRadical (∏ j, (a j).natAbs) := by linarith
    have hLogRNonneg2 : 0 ≤ Real.log (primeRadical (∏ j, (a j).natAbs) : ℝ) := Real.log_nonneg hR
    rw [← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by linarith)]
    have hLogAbsLe : Real.log |(a i : ℝ)| ≤ Real.log (intSupNorm a) := Real.log_le_log (by linarith) (hle i)
    have hNonneg : (0 : ℝ) ≤ A (m + 2) 1 0 := Nat.cast_nonneg _
    have hcast : ((integerRadicalBoundConstant A (m + 2) : ℕ) : ℝ) =
        2 * (A (m + 2) 1 0 : ℝ) + (((m + 2).choose 2 : ℕ) : ℝ) + 1 := by
      simp only [integerRadicalBoundConstant]; push_cast; ring
    rw [hcast]
    have hNonneg6 : (0 : ℝ) ≤ (((m + 2).choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hNonneg6 ⊢
    have hU' := mul_le_mul_of_nonneg_left hU (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ).choose 2 : ℝ) + 1)
    push_cast at hU'
    nlinarith [mul_nonneg hNonneg hLogRNonneg2, mul_nonneg hNonneg6 hLogRNonneg2, mul_le_mul_of_nonneg_left hHalfLeLogTwo hNonneg]

end ArithmeticCore.Roth2.Subspace2
