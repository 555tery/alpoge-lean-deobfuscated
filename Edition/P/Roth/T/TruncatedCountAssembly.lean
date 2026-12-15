/- Reading edition
Derives logarithmic height bounds for the split coordinate and value parts and combines
prime-power, grouping, and threshold estimates to prove the truncated count assembly.
-/

module
public import P.Roth.F.FactorSystemPolynomialBounds
public import P.Roth.F.FactorSystemPointProperties
public import P.Roth.F.FactorThresholdInequalityCorollaries

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_y_sub_log_leading_le_height {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : leadingCofactorOfY a₀ y m * leadingDivisorOfY a₀ y m = y.natAbs) (hc : leadingDivisorOfY a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ integerLogHeight (leadingCofactorOfY a₀ y m : ℤ) := by
  have hyReal : (0 : ℝ) < y := by exact_mod_cast hy
  have hEstimate20 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) * (leadingDivisorOfY a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, hEstimate20, abs_of_pos hyReal]
  have hc1 : leadingDivisorOfY a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have hQRealLe2 : ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hEstimate20]
    exact_mod_cast hc1
  have hcpos : 0 < ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (leadingDivisorOfY a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR hyReal.ne
    · exact_mod_cast h0
  have huPos : 0 < ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (leadingCofactorOfY a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR hyReal.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    have : 0 < leadingCofactorOfY a₀ y m := by exact_mod_cast huPos
    exact_mod_cast this
  have hlu : integerLogHeight (leadingCofactorOfY a₀ y m : ℤ) = Real.log ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) := by
    rw [integerLogHeight, Int.cast_natCast, abs_of_pos huPos, max_eq_right hu1]
  have hlBound3 : Real.log y = Real.log ((leadingCofactorOfY a₀ y m : ℕ) : ℝ) + Real.log ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul huPos.ne' hcpos.ne', hyR]
  have hlc : Real.log ((leadingDivisorOfY a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos hQRealLe2
  rw [hlu]
  linarith

theorem log_val_sub_log_leading_le_coprime {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : coprimePartOfValue a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / coprimePartOfValue a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (coprimePartOfValue a₀ y m) := by
  have hEstimate20 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have hSPos3 : 0 < coprimePartOfValue a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have hQPos2 : 0 < m.natAbs / coprimePartOfValue a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have hQPos3 : ((coprimePartOfValue a₀ y m : ℕ) : ℝ) * ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, hEstimate20]
  have hQuotLeAbs : ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← hEstimate20]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have hsAux2 : (0 : ℝ) < (coprimePartOfValue a₀ y m : ℕ) := by exact_mod_cast hSPos3
  have hQuotPos2 : (0 : ℝ) < ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) := by exact_mod_cast hQPos2
  have h1 : Real.log |(m : ℝ)| = Real.log ((coprimePartOfValue a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs /
      coprimePartOfValue a₀ y m : ℕ) : ℝ) := by
    rw [← hQPos3, Real.log_mul hsAux2.ne' hQuotPos2.ne']
  have h2 : Real.log ((m.natAbs / coprimePartOfValue a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hQuotPos2 hQuotLeAbs
  linarith

set_option maxHeartbeats 400000 in
theorem truncated_count_assembly : truncatedCountAssembly := by
  intro hM hS hT hE hFG hAnalytic4 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF hTop3 x y hx hy hxy hxH hyHeight hm hBoundCast
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, evalBinary F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, hMulLe⟩ : ∃ m : ℤ, evalBinary F x y = m := ⟨_, rfl⟩
  have haZeroNe : a₀ ≠ 0 := ha₀ ▸ hTop3
  have hm' : m ≠ 0 := hMulLe ▸ hm
  by_contra hcon
  push Not at hcon
  rw [hMulLe] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, hHeightPos3, hnNonneg, _, hhk, hKLower3, hdk, hrk, hRBound2, hdt, hR5, _, hComparison35, hGrowthAux18, _⟩ := hG'
  have hkBound5 : 1 ≤ k := by omega
  have hkBound6 : 2 ≤ k := by omega
  have hdLeK : d ≤ k := by omega
  have hrSqAddOne : r ^ 2 + 1 ≤ k := by linarith
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hFourMulDAddTwoLeK : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hkPos : (0 : ℝ) < k := by linarith
  have hKAddELeSmallK : ((K : ℝ) + e) ≤ k := by exact_mod_cast hKLower3
  have hFourLeKAddE : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hHeightPos3
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hTop3 (by simp [evalBinary])
  have hLBound2 : 1 ≤ binaryCoeffNorm F := one_le_padded_tensor_of_ne_zero2 hF0
  obtain ⟨hf3, hLogDef3⟩ : ∃ hf3 : ℝ, hf3 = Real.log (binaryCoeffNorm F) := ⟨_, rfl⟩
  have hRootLogNonneg : 0 ≤ hf3 := hLogDef3 ▸ Real.log_nonneg hLBound2
  obtain ⟨H, hHEqMin⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← hHEqMin] at hBoundCast hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hHLeX : H ≤ x := hHEqMin ▸ min_le_left _ _
  have hHLeY : H ≤ y := hHEqMin ▸ min_le_right _ _
  have hOneLeH : 1 ≤ H := hHEqMin ▸ le_min hx1 hy1
  have hHPos : 0 < H := by linarith
  have hxUpper : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHEqMin, h2]
      nlinarith
    · rw [hHEqMin, h2]
      exact h1
  have hyUpper : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast hyHeight
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [hHEqMin, h2]
      exact h1
    · rw [hHEqMin, h2]
      nlinarith
  obtain ⟨logH, hLogHDef⟩ : ∃ logH : ℝ, logH = Real.log H := ⟨_, rfl⟩
  rw [← hLogHDef] at hBoundCast hcon
  unfold logHeightThresholdConstant at hBoundCast
  push_cast at hBoundCast
  rw [← hLogDef3] at hBoundCast
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at hBoundCast
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * hf3 = (k : ℝ) * k * hf3 + 2 * k * hf3 + hf3 := by rw [hcd]; ring
  have hHeightBound : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have hJNonneg2 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hWitness2 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 hJNonneg2
  have hDenPos : (Q : ℝ) * hf3 * 1 ≤ Q * hf3 * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hQNonneg hRootLogNonneg)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg hQNonneg hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * hf3 := mul_nonneg (mul_nonneg hJNonneg2 hc0) hRootLogNonneg
  have hn3 : (0 : ℝ) ≤ Q * c * hf3 := mul_nonneg (mul_nonneg hQNonneg hc0) hRootLogNonneg
  have hnLarge2 : (0 : ℝ) ≤ c * hf3 := mul_nonneg hc0 hRootLogNonneg
  have hFifthPowerBound : (0 : ℝ) ≤ J₀ * c := mul_nonneg hJNonneg2 hc0
  have hPowLe : c * (1 + hf3) ≤ logH := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ logH := by linarith
  have hQl : (Q : ℝ) * hf3 ≤ logH := by linarith
  have hOneLeFactor2 : 1 ≤ logH := by linarith
  have hFactorPos : 0 < logH := by linarith
  have hStepNonneg : (0 : ℝ) ≤ (k : ℝ) * k * hf3 := by positivity
  have hkQuadraticLe : (k : ℝ) * k + 2 * k * hf3 ≤ logH := by linarith
  have hLogLeMul : hf3 ≤ (k : ℝ) * hf3 := le_mul_of_one_le_left hRootLogNonneg (by exact_mod_cast hkBound5)
  have hLogDAddTwoUpper : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hLogNonneg43 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hxBound2 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → integerLogHeight v ≤ Real.log ((d : ℝ) + 2) + logH := by
    intro v hv1 hvUpper
    have hvPos2 : (0 : ℝ) < v := by linarith
    have hEvalNeZero3 : v ≠ 0 := by exact_mod_cast hvPos2.ne'
    have hDistLe5 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hEvalNeZero3, abs_of_pos hvPos2, hLogHDef, ← Real.log_mul hDistLe5 hHPos.ne']
    exact Real.log_le_log hvPos2 hvUpper
  have hLogHLeHeight : ∀ v : ℤ, H ≤ (v : ℝ) → logH ≤ integerLogHeight v := by
    intro v hHLeV
    have hvPos2 : (0 : ℝ) < v := by linarith
    have hEvalNeZero3 : v ≠ 0 := by exact_mod_cast hvPos2.ne'
    rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hEvalNeZero3, abs_of_pos hvPos2, hLogHDef]
    exact Real.log_le_log hHPos hHLeV
  have hxLogHeightUpper := hxBound2 x hx1 hxUpper
  have hlBound3 := hxBound2 y hy1 hyUpper
  have hLogHLeXHeight := hLogHLeHeight x hHLeX
  have hHeightYLower := hLogHLeHeight y hHLeY
  obtain ⟨J, hJEq⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * logH := ⟨_, rfl⟩
  have hJPos : 0 < J := by
    rw [hJEq]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this hFactorPos
  have hJDivFour : J / 4 = ((d : ℝ) + 2) * logH := by rw [hJEq]; ring
  have hFactorLeJ : logH ≤ J := by
    have := mul_nonneg hdNonneg hFactorPos.le
    rw [hJEq]; linarith
  obtain ⟨lam, hLamEq⟩ : ∃ lam : ℝ, lam = logH / J := ⟨_, rfl⟩
  obtain ⟨s, hSEq⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hSEq]; positivity
  have hLamNonneg : 0 ≤ lam := by
    rw [hLamEq]
    exact div_nonneg hFactorPos.le hJPos.le
  obtain ⟨w, hVariance⟩ : ∃ w : ℝ, w = s * logH := ⟨_, rfl⟩
  have hWeightEqBound : ((K : ℝ) + e) * w = logH := by
    rw [hVariance, hSEq]
    field_simp
  have hw0 : 0 ≤ w := by rw [hVariance]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + hf3) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + hf3)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right hKAddELeSmallK hw0
      linarith
    exact le_of_mul_le_mul_left h1 hkPos
  have hBasicBound : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, hlmDef⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have hHeightAux3 : integerLogHeight m = lm := by rw [hlmDef]; exact Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have hLogNormAux : 0 ≤ lm := hlmDef ▸ Real.log_nonneg hm1
  have hlmLogBound : lm ≤ hf3 + d * Real.log ((d : ℝ) + 2) + d * logH := by
    have hXZero : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hxUpper
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact hyUpper
    have h1 := abs_eval_homogeneous_le_norm_mul_pow hF.1 hxa hya
    rw [hMulLe] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos hLBound2).ne' (pow_pos hXZero _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' hHPos.ne'] at h2
    rw [hlmDef, hLogDef3, hLogHDef]
    linarith
  have hdSuccLeKSq : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) hkPos.le
  have hdLogLe : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hLogDAddTwoUpper hdNonneg
  have hlmSuccBound : lm ≤ ((d : ℝ) + 1) * logH := by linarith
  have hlmQuarter : lm ≤ J / 4 := by rw [hJDivFour]; linarith
  have hlmScaledBound : lm ≤ d * (1 + s) * logH := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + hf3)) ≤ d * w := mul_le_mul_of_nonneg_left hwk hdNonneg
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this hdNonneg
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * hf3 := by positivity
    have h4 : hf3 ≤ d * hf3 := le_mul_of_one_le_left hRootLogNonneg hBasicBound
    have h5 : d * (1 + s) * logH = d * logH + d * w := by rw [hVariance]; ring
    rw [h5]
    linarith
  have hNBound : 0 ≤ truncatedLogCounting (n - 1) m := by
    unfold truncatedLogCounting
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have hExponentNonneg4 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hFactorPos
    linarith
  have hBeta2 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hBetaMulR : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast hComparison35
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right hBeta2 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have hNormBound : (n : ℝ) / r * lm ≤ β / 2 * logH := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * logH) :=
      mul_le_mul_of_nonneg_left hlmSuccBound (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * logH) = (n : ℝ) / r * ((d : ℝ) + 1) * logH := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 hFactorPos.le
    linarith
  obtain ⟨la, hLaVal⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have hA7 : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs haZeroNe
    exact_mod_cast this
  have hLimitEq : |(a₀ : ℝ)| ≤ binaryCoeffNorm F := by
    have h1 := abs_eval_homogeneous_le_norm_mul_pow (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have hLambdaAux5 : 0 ≤ la := hLaVal ▸ Real.log_nonneg hA7
  have hlaBound : la ≤ hf3 := by rw [hLaVal, hLogDef3]; exact Real.log_le_log (lt_of_lt_of_le one_pos hA7) hLimitEq
  have hla : 2 * (k : ℝ) * la ≤ logH := by
    have h1 : (k : ℝ) * la ≤ k * hf3 := mul_le_mul_of_nonneg_left hlaBound hkPos.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, hDivisorSpec3, hRatioBound5, _⟩ := hS a₀ y m haZeroNe hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [hMulLe]; exact h2))
  obtain ⟨hLabelCoord, hIntHeightDef⟩ : ∃ hLabelCoord : ℝ, hLabelCoord = integerLogHeight ((leadingCofactorOfY a₀ y m :
      ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : logH - la ≤ hLabelCoord := by
    have h1 := log_y_sub_log_leading_le_height haZeroNe hy hu hcd
    have hBoundLeLogY : logH ≤ Real.log y := by rw [hLogHDef]; exact Real.log_le_log hHPos hHLeY
    rw [hIntHeightDef]
    rw [← hLaVal] at h1
    linarith
  clear hu
  obtain ⟨G, hG2⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m) := ⟨_, rfl⟩
  have hLogDiffLe2 : lm - la ≤ Real.log (coprimePartOfValue a₀ y m) := by
    rw [hlmDef, hLaVal]
    exact log_val_sub_log_leading_le_coprime haZeroNe hm' hDivisorSpec3 hRatioBound5
  have hGAux7 : lm - la - (d - κ) * logH + 3 / 2 * β * logH ≤ G := by
    have h1 := hFG hT n r a₀ y m hR5 hnr (by omega) hm'
    rw [← hlmDef, ← hG2] at h1
    linarith
  obtain ⟨hGamma, hGammaBound7⟩ := factor_threshold_energy_bound hAnalytic4 hG hFactorPos hJEq hLamEq hSEq
      hLambdaAux5 hla hLogNormAux hlmScaledBound hlu hGAux7
  obtain ⟨hGamma2, hGammaEstimate⟩ := factor_height_term_bound hG hFactorPos hLogHLeXHeight hHeightYLower hJEq hLamEq hSEq
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * logH := le_mul_of_one_le_right (by linarith) hOneLeFactor2
  have hxJ : integerLogHeight x ≤ J / 4 := by rw [hJDivFour]; linarith
  have hJAux6 : integerLogHeight y ≤ J / 4 := by rw [hJDivFour]; linarith
  have hCardSmall : integerLogHeight (evalBinary F x y) ≤ J / 4 := by rw [hMulLe, hHeightAux3]; exact hlmQuarter
  have hzJ : ∀ l, integerLogHeight (factorSystemPoint r F x y l) ≤ J / 4 :=
      factorSystemPoint_height_le hM hS hT hE hF.1 hTop3 hy hxy hm hR5 hxJ hJAux6 hCardSmall
  have hOneJ : integerLogHeight (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.integer_log_height_eq_zero_of_abs_le_one3 (by norm_num)]
    linarith
  have hEvalHeightQuarter : ∀ j f, integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials
      (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 3)
      · simpa [factorConstraintPolynomials] using hOneJ
    · simpa [factorConstraintPolynomials] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 0)
      · simpa [factorConstraintPolynomials] using hzJ (Sum.inl 1)
    · simpa [factorConstraintPolynomials] using hOneJ
  obtain ⟨D, hD0, hDEstimate2, hND⟩ := hN F hF hTop3
  have hMBound : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have hmHeightQuarter : integerLogHeight m ≤ J / 4 := by rw [hHeightAux3]; exact hlmQuarter
  have hBaseEq : integerLogHeight (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.integer_log_height_mul_le4 (x * y * m) D
    have h2 := Liouville.integer_log_height_mul_le4 (x * y) m
    have h3 := Liouville.integer_log_height_mul_le4 x y
    have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hkBound5
    have hKLe : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left hOneLeKReal hkPos.le
    have hDHeightLe : integerLogHeight D ≤ logH := by
      rw [← hLogDef3] at hDEstimate2
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hkBound6) hJPos.le
    linarith
  have hSum : ∑ f : FactorConstraintIdx (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 f)) / J) =
          (K * hLabelCoord + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m)) := by
      intro i
      have hpos := factor_constraint_eval_pos hM hS hF.1 hTop3 hx hy hxy hm 0 (Sum.inr i)
      have hRealization : eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inr i)) =
          (primePowerGroup r i a₀ y m : ℤ) := by
        simp [factorConstraintPolynomials, factorSystemPoint, ha₀, hMulLe]
      rw [hRealization] at hpos ⊢
      have hpAux3 : (0 : ℝ) < ((primePowerGroup r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.integer_log_height_eq_log_abs_of_ne_zero4 hpos.ne', Int.cast_natCast, abs_of_pos hpAux3]
      simp only [factorConstraintExponents, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (primePowerGroup r i a₀ y m)),
      ← hG2]
    have h0 : eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (leadingCofactorOfY a₀ y m : ℤ) := by
      simp [factorConstraintPolynomials, factorSystemPoint, ha₀, hMulLe]
    rw [h0, ← hIntHeightDef]
    simp only [factorConstraintExponents, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have hPAux3 : ∑ f : FactorConstraintIdx (r ^ 2 + 1), ((factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (integerLogHeight (eval (factorSystemPoint r F x y) (factorConstraintPolynomials (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (integerLogHeight x / J) + ((3 * h : ℕ) : ℝ) * (integerLogHeight y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [factorConstraintExponents, factorConstraintPolynomials, factorSystemPoint]
  obtain ⟨τ, hDiffAt⟩ : ∃ τ : FactorSystemVar (r ^ 2 + 1) → ℝ, τ = fun l => integerLogHeight (factorSystemPoint r F x y l) / J := ⟨_, rfl⟩
  have hTauEstimate2 : ∀ l, τ l * J = integerLogHeight (factorSystemPoint r F x y l) := fun l => by rw [hDiffAt,
      div_mul_cancel₀ _ hJPos.ne']
  have hTauNonneg : ∀ l, 0 ≤ τ l := fun l => by
    rw [hDiffAt]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) hJPos.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := hRBound2
  obtain ⟨p, hp, hpM, hkp, hEvalZero⟩ := hC J (factorSystemPoint r F x y) (factorRelations F (r ^ 2 + 1))
      (factorConstraintPolynomials (r ^ 2 + 1))
    (factorConstraintExponents (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (rothVanishingThresholds (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logH))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(hTauEstimate2 l).ge, le_of_mul_le_mul_right (by rw [hTauEstimate2 l]; linarith [hzJ l]) hJPos⟩)
    (fun i => ⟨polynomial_bound_factor_relations hF.1 hdLeK hrSqAddOne hkBound6 hLBound2 (by rw [← hLogDef3]; linarith) i,
      eval_factor_relation_eq_zero hM hS hT hE hF.1 hTop3 hy hxy hm hR5 i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨polynomial_bound_factor_constraints hkBound5 hJPos.le 0 f, ?_,
          factor_constraint_eval_pos hM hS hF.1 hTop3 hx hy hxy hm 0 f,
          hEvalHeightQuarter 0 f⟩, factor_constraint_evals_coprime hS hT hE hxy hm hR5 0, hGamma, le_of_le_of_eq hGammaBound7 hSum.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨polynomial_bound_factor_constraints hkBound5 hJPos.le _ f, ?_,
          factor_constraint_eval_pos hM hS hF.1 hTop3 hx hy hxy hm _ f,
          hEvalHeightQuarter _ f⟩, factor_constraint_evals_coprime hS hT hE hxy hm hR5 _, hGamma2,
              le_of_le_of_eq hGammaEstimate hPAux3.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    hMBound hBaseEq
  have hTauLe : ∀ l, τ l = integerLogHeight (factorSystemPoint r F x y l) / J := fun l => by rw [hDiffAt]
  have hDivJLeMulLam : ∀ a c : ℝ, a ≤ c * logH → a / J ≤ c * lam := fun a c h => by
    rw [hLamEq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h hJPos.le
  have hsAux7 : Real.log ((d : ℝ) + 2) ≤ s * logH := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * hf3 := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← hVariance]
    linarith
  have hZero : factorSystemPoint r F x y (Sum.inl 0) = x := rfl
  have hLt : factorSystemPoint r F x y (Sum.inl 1) = y := rfl
  have hz2 : factorSystemPoint r F x y (Sum.inl 2) = m := hMulLe
  have hTauEstimate : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [hTauLe, hZero]
    exact hDivJLeMulLam _ _ (by linarith)
  have hTau2 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [hTauLe, hLt]
    exact hDivJLeMulLam _ _ (by linarith)
  have hTau3 : τ (Sum.inl 2) ≤ lm / logH * lam := by
    have h1 : lm / logH * lam = lm / J := by
      rw [hLamEq]
      field_simp
    rw [hTauLe, hz2, hHeightAux3, h1]
  have hlmRatio : lm / logH ≤ d * (1 + s) := by
    rw [div_le_iff₀ hFactorPos]
    linarith
  obtain ⟨P, hP, hPNonzero⟩ := hND x y hx hy hxy hm p hp hkp (by rw [hMulLe]; exact hpM) lam s (lm /
      logH) τ hLamNonneg hs0 (div_nonneg hLogNormAux hFactorPos.le)
    hlmRatio hTauNonneg hTauEstimate hTau2 hTau3
  exact hPNonzero (hEvalZero P hP)

end ArithmeticCore.Roth2
