/- Reading edition
Bounds the separation of first coordinates of two points in a scaled box using polynomial
value bounds and the separation of their second coordinates.
-/

module
public import P.Arithmetic.P.PolynomialDividedDifferenceBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2

namespace BoxSeparation

def boxSeparationPoly {ι : Type*} (k : ℕ) (a : ℝ) (ua_mem_univ FrameSolutionRing : Finset ι) (c : ι → ℝ) (p d : ι → ℕ) (s t : ℝ) : ℝ :=
  a * s ^ 2 * t ^ k + ∑ i ∈ ua_mem_univ, c i * t ^ d i + ∑ i ∈ FrameSolutionRing, c i * s ^ p i * t ^ d i

theorem mul_two_mul_pow_le_pow_bound {σ Y : ℝ} (hσ : 0 < σ) (hY : 1 ≤ Y) (hSigmaY2 : σ ≤ Y) {k p j : ℕ} (hp : 1 ≤ p)
    (hpj : p + j ≤ k + 1) (hNonzero : ¬ (p = 1 ∧ j = k)) :
    Y * ((2 * σ) ^ p * Y ^ j) ≤ 2 ^ p * (σ * (1 + σ)) * Y ^ k := by
  have hRev : 0 ≤ Y ^ k := by positivity
  rcases Nat.lt_or_ge p 2 with h | h
  · obtain rfl : p = 1 := by omega
    have hj : j + 1 ≤ k := by omega
    have h1 : Y ^ (j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ 1 * Y ^ j) = 2 * σ * Y ^ (j + 1) := by ring
      _ ≤ 2 * σ * Y ^ k := by gcongr
      _ ≤ 2 ^ 1 * (σ * (1 + σ)) * Y ^ k := by
        have h3 : 0 ≤ σ ^ 2 * Y ^ k := by positivity
        nlinarith [h3]
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
    have hj : q + j + 1 ≤ k := by omega
    have h1 : σ ^ q ≤ Y ^ q := pow_le_pow_left₀ hσ.le hSigmaY2 q
    have h2 : Y ^ (q + j + 1) ≤ Y ^ k := pow_le_pow_right₀ hY hj
    calc Y * ((2 * σ) ^ (q + 2) * Y ^ j) = 2 ^ (q + 2) * σ ^ 2 * (σ ^ q * Y ^ (j + 1)) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * (Y ^ q * Y ^ (j + 1)) := by gcongr
      _ = 2 ^ (q + 2) * σ ^ 2 * Y ^ (q + j + 1) := by ring
      _ ≤ 2 ^ (q + 2) * σ ^ 2 * Y ^ k := by gcongr
      _ ≤ 2 ^ (q + 2) * (σ * (1 + σ)) * Y ^ k := by gcongr; nlinarith

theorem abs_sub_le_of_small_box_values {ι : Type*} (k : ℕ) (a : ℝ) (ha : a ≠ 0) (ua_mem_univ FrameSolutionRing :
    Finset ι) (c : ι → ℝ) (p d : ι → ℕ)
    (hSA : ∀ i ∈ ua_mem_univ, c i ≠ 0) (hinj : Set.InjOn d ua_mem_univ)
    (hSR : ∀ i ∈ FrameSolutionRing, 1 ≤ p i ∧ p i + d i ≤ k + 1 ∧ ¬ (p i = 1 ∧ d i = k)) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
      G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧
        e * B ≤ |t i| ∧ e * |t i| ≤ B ∧ |boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s i) (t i)| ≤ G) →
      |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = e ^ 2 := ⟨_, rfl⟩
  have hRhoPos : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨levelSet2, UniformBoundsAndPairImplication, hA⟩ := scaled_divided_difference_le_eval ua_mem_univ c d hRhoPos hSA hinj
  obtain ⟨ModelDimensionFormula, hCastEq⟩ : ∃ x : ℝ, x = ∑ i ∈ FrameSolutionRing, |c i| * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨kP, hKP⟩ : ∃ x : ℝ, x = ∑ i ∈ FrameSolutionRing, |c i| * p i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨derivSum, hDerivEval⟩ : ∃ x : ℝ, x = ∑ i ∈ FrameSolutionRing, |c i| * d i * 2 ^ p i := ⟨_, rfl⟩
  obtain ⟨prodCoeff, hProdLe4⟩ : ∃ x : ℝ, x = 4 * k * |a| + max levelSet2 0 * (1 + 4 * |a| + ModelDimensionFormula) + derivSum := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ x : ℝ, x = |a| * ρ ^ k := ⟨_, rfl⟩
  have ha0 : 0 < |a| := abs_pos.mpr ha
  have hLBound : 0 < L := by rw [hL]; positivity
  have hKNonneg12 : 0 ≤ ModelDimensionFormula := by rw [hCastEq]; exact Finset.sum_nonneg fun i _ => by positivity
  have hKPNonneg : 0 ≤ kP := by rw [hKP]; exact Finset.sum_nonneg fun i _ => by positivity
  have hDerivSumNonneg : 0 ≤ derivSum := by rw [hDerivEval]; exact Finset.sum_nonneg fun i _ => by positivity
  have hMaxNonneg4 : 0 ≤ max levelSet2 0 := le_max_right _ _
  have hProdNonneg14 : 0 ≤ prodCoeff := by rw [hProdLe4]; positivity
  have hqPos2 : 0 ≤ (kP + 2 + prodCoeff) / L := by positivity
  refine ⟨2 + |UniformBoundsAndPairImplication| + (kP + 2 + prodCoeff) / L, by linarith [abs_nonneg UniformBoundsAndPairImplication], ?_⟩
  intro B σ G s t hB hSigmaAction4 hσ hG hs _ht hPeriod
  obtain ⟨C, hC⟩ : ∃ x : ℝ, x = 2 + |UniformBoundsAndPairImplication| + (kP + 2 + prodCoeff) / L := ⟨_, rfl⟩
  rw [← hC] at hB hSigmaAction4 ⊢
  have hCMul : kP + 2 + prodCoeff ≤ C * L := by
    have h1 : (kP + 2 + prodCoeff) / L * L = kP + 2 + prodCoeff := div_mul_cancel₀ _ hLBound.ne'
    have h2 : 0 ≤ (2 + |UniformBoundsAndPairImplication|) * L := by positivity
    rw [hC, add_mul, h1]; linarith
  have hCTwoLe : 2 ≤ C := by rw [hC]; linarith [abs_nonneg UniformBoundsAndPairImplication]
  have hCAux3 : UniformBoundsAndPairImplication ≤ C := by rw [hC]; linarith [le_abs_self UniformBoundsAndPairImplication]
  obtain ⟨tZero, vZero, hT0Lt, hPeriodZero, hNz2⟩ := hPeriod 0
  obtain ⟨tOne, vOne, hT1Lt, hPeriodOne2, hv1⟩ := hPeriod 1
  have hB0 : 0 < B := by linarith
  have hSigma : 0 < σ := by
    by_contra hn
    rw [not_lt] at hn
    linarith [mul_le_mul_of_nonneg_right hn hB0.le]
  have he1 : e ≤ 1 := by
    have h1 : e * (e * B) ≤ B := le_trans (mul_le_mul_of_nonneg_left hT0Lt he.le) hPeriodZero
    by_contra hn
    rw [not_le] at hn
    have h3 : 1 < e * e := one_lt_mul_of_lt_of_le hn hn.le
    have h4 : B < (e * e) * B := lt_mul_of_one_lt_left hB0 h3
    rw [mul_assoc] at h4
    linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = B / e := ⟨_, rfl⟩
  have hBDef2 : B ≤ Y := by rw [hY, le_div_iff₀ he]; exact mul_le_of_le_one_right hB0.le he1
  have hYNonneg : 0 < Y := by linarith
  have hYBound : 1 ≤ Y := by linarith
  have hSigmaY2 : σ ≤ Y := by linarith
  have htY : ∀ i, |t i| ≤ Y := fun i => by
    rw [hY, le_div_iff₀ he]; linarith [(hPeriod i).2.2.2.1]
  have hYEstimate2 : ∀ i, ρ * Y ≤ |t i| := fun i => by
    have h1 : ρ * Y = e * B := by rw [hρ, hY]; field_simp
    rw [h1]; exact (hPeriod i).2.2.1
  have hCLeSigmaY : C ≤ σ * Y := le_trans hSigmaAction4 (mul_le_mul_of_nonneg_left hBDef2 hSigma.le)
  have hNonneg10 : C ≤ Y := le_trans hB hBDef2
  have hOneAddSigmaLe : 1 + σ ≤ σ * Y := by
    have h2 : σ * 2 ≤ σ * Y := mul_le_mul_of_nonneg_left (by linarith) hSigma.le
    linarith
  have hOneAddSigmaMulLe : (1 + σ) * C ≤ 2 * (σ * Y) := by
    have h2 : σ * C ≤ σ * Y := mul_le_mul_of_nonneg_left hNonneg10 hSigma.le
    have h3 : (1 + σ) * C = C + σ * C := by ring
    linarith
  have hGNonneg : 0 ≤ G := le_trans (abs_nonneg _) hNz2
  have hGEvalZero : G ≤ σ ^ 2 * Y ^ k :=
    le_trans hG (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB0.le hBDef2 k) (by positivity))
  have hw1 : ∀ i ∈ FrameSolutionRing, Y * ((2 * σ) ^ p i * Y ^ d i) ≤ 2 ^ p i * (σ * (1 + σ)) * Y ^ k :=
    fun i hi => mul_two_mul_pow_le_pow_bound hSigma hYBound hSigmaY2 (hSR i hi).1 (hSR i hi).2.1 (hSR i hi).2.2
  have hWeightAux4 : ∀ i ∈ FrameSolutionRing, (2 * σ) ^ p i * Y ^ d i ≤ 2 ^ p i * σ ^ 2 * Y ^ k := fun i hi => by
    have h3 : 2 ^ p i * (σ * (1 + σ)) * Y ^ k ≤ Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by
      have h4 : 0 ≤ (2 : ℝ) ^ p i * σ * Y ^ k := by positivity
      calc 2 ^ p i * (σ * (1 + σ)) * Y ^ k = (2 ^ p i * σ * Y ^ k) * (1 + σ) := by ring
        _ ≤ (2 ^ p i * σ * Y ^ k) * (σ * Y) := mul_le_mul_of_nonneg_left hOneAddSigmaLe h4
        _ = Y * (2 ^ p i * σ ^ 2 * Y ^ k) := by ring
    exact le_of_mul_le_mul_left (le_trans (hw1 i hi) h3) hYNonneg
  have homogeneous_eq_span_variable_pow : ∀ i, ∀ n : ℕ, |s i| ^ n ≤ (2 * σ) ^ n := fun i n =>
    pow_le_pow_left₀ (abs_nonneg _) (hPeriod i).2.1 n
  have htp : ∀ i, ∀ n : ℕ, |t i| ^ n ≤ Y ^ n := fun i n => pow_le_pow_left₀ (abs_nonneg _) (htY i) n
  obtain ⟨hParamEq, hPR⟩ : ∃ x : ℝ, x = ∑ i ∈ FrameSolutionRing, c i * powerDividedDifference2 (s 0) (s 1) (p i) * t 0 ^ d i := ⟨_, rfl⟩
  obtain ⟨IsAdmissible10, hQLeAux⟩ : ∃ x : ℝ, x = ∑ i ∈ ua_mem_univ, c i * powerDividedDifference2 (t 0) (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨modulusBound, hQR⟩ : ∃ x : ℝ, x = ∑ i ∈ FrameSolutionRing, c i * s 1 ^ p i * powerDividedDifference2 (t 0)
      (t 1) (d i) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = a * (s 0 + s 1) * t 0 ^ k + hParamEq := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ x : ℝ, x = a * s 1 ^ 2 * powerDividedDifference2 (t 0) (t 1) k + IsAdmissible10 + modulusBound := ⟨_, rfl⟩
  have auxiliaryBlockCompatibility : boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 0) (t 0) -
      boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1) =
      (s 0 - s 1) * P + (t 0 - t 1) * Q := by
    have eA : ∑ i ∈ ua_mem_univ, c i * t 0 ^ d i - ∑ i ∈ ua_mem_univ, c i * t 1 ^ d i = (t 0 - t 1) * IsAdmissible10 := by
      rw [← Finset.sum_sub_distrib, hQLeAux, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i) * pow_sub_pow_factor (t 0) (t 1) (d i)
    have inverseStageScale : ∑ i ∈ FrameSolutionRing, c i * s 0 ^ p i * t 0 ^ d i - ∑ i ∈ FrameSolutionRing, c i * s 1 ^ p i * t 1 ^ d i =
        (s 0 - s 1) * hParamEq + (t 0 - t 1) * modulusBound := by
      rw [← Finset.sum_sub_distrib, hPR, hQR, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (c i * t 0 ^ d i) * pow_sub_pow_factor (s 0) (s 1) (p i) +
        (c i * s 1 ^ p i) * pow_sub_pow_factor (t 0) (t 1) (d i)
    have hBezout3 := pow_sub_pow_factor (t 0) (t 1) k
    simp only [boxSeparationPoly]
    rw [hP, hQ]
    linear_combination eA + inverseStageScale + (a * s 1 ^ 2) * hBezout3
  have hScaledAbsLe : 2 * σ * Y * |hParamEq| ≤ kP * (σ * (1 + σ)) * Y ^ k := by
    have h1 : 2 * σ * Y * |hParamEq| ≤
        ∑ i ∈ FrameSolutionRing, 2 * σ * Y * (|c i| * |powerDividedDifference2 (s 0) (s 1) (p i)| * |t 0| ^ d i) := by
      rw [← Finset.mul_sum, hPR]
      refine mul_le_mul_of_nonneg_left
        (le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)) (by positivity)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_mul, abs_pow]
    refine le_trans h1 ?_
    rw [hKP, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hq := scaled_power_divided_difference_le (hPeriod 0).2.1 (hPeriod 1).2.1 (p i)
    calc 2 * σ * Y * (|c i| * |powerDividedDifference2 (s 0) (s 1) (p i)| * |t 0| ^ d i)
        = |c i| * ((2 * σ) * |powerDividedDifference2 (s 0) (s 1) (p i)|) * (Y * |t 0| ^ d i) := by ring
      _ ≤ |c i| * (p i * (2 * σ) ^ p i) * (Y * Y ^ d i) := by
          gcongr
          exact htY 0
      _ = |c i| * p i * (Y * ((2 * σ) ^ p i * Y ^ d i)) := by ring
      _ ≤ |c i| * p i * (2 ^ p i * (σ * (1 + σ)) * Y ^ k) :=
          mul_le_mul_of_nonneg_left (hw1 i hi) (by positivity)
      _ = |c i| * p i * 2 ^ p i * (σ * (1 + σ)) * Y ^ k := by ring
  have hAbsEstimate : |hParamEq| ≤ L * σ * Y ^ k := by
    have hpos : 0 < 2 * σ * Y := by positivity
    have hRev : 0 ≤ Y ^ k := by positivity
    have h1 : 2 * σ * Y * (C * |hParamEq|) ≤ 2 * σ * Y * (kP * σ * Y ^ k) := by
      calc 2 * σ * Y * (C * |hParamEq|) = C * (2 * σ * Y * |hParamEq|) := by ring
        _ ≤ C * (kP * (σ * (1 + σ)) * Y ^ k) := by gcongr
        _ = (kP * σ * Y ^ k) * ((1 + σ) * C) := by ring
        _ ≤ (kP * σ * Y ^ k) * (2 * (σ * Y)) := by gcongr
        _ = 2 * σ * Y * (kP * σ * Y ^ k) := by ring
    have h2 : C * |hParamEq| ≤ kP * σ * Y ^ k := le_of_mul_le_mul_left h1 hpos
    have h3 : kP * σ * Y ^ k ≤ (C * L) * σ * Y ^ k := by gcongr; linarith
    have h4 : C * |hParamEq| ≤ C * (L * σ * Y ^ k) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  have hsub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  have hsum : |s 0 + s 1| = |s 0| + |s 1| := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (by linarith)]
    · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (by linarith)]; ring
  have hMainBound : 2 * (L * σ * Y ^ k) ≤ |a * (s 0 + s 1) * t 0 ^ k| := by
    rw [abs_mul, abs_mul, abs_pow, hsum, hL]
    have h1 : (ρ * Y) ^ k ≤ |t 0| ^ k := pow_le_pow_left₀ (by positivity) (hYEstimate2 0) k
    have h2 : 2 * σ ≤ |s 0| + |s 1| := by linarith
    calc 2 * (|a| * ρ ^ k * σ * Y ^ k) = |a| * (2 * σ) * (ρ * Y) ^ k := by ring
      _ ≤ |a| * (|s 0| + |s 1|) * |t 0| ^ k := by gcongr
  have hPb : L * σ * Y ^ k ≤ |P| := by
    have h1 := abs_add_le P (-hParamEq)
    rw [abs_neg, show P + -hParamEq = a * (s 0 + s 1) * t 0 ^ k by rw [hP]; ring] at h1
    linarith
  have hA1 : |∑ i ∈ ua_mem_univ, c i * t 1 ^ d i| ≤ (1 + 4 * |a| + ModelDimensionFormula) * (σ ^ 2 * Y ^ k) := by
    have hR1 : |∑ i ∈ FrameSolutionRing, c i * s 1 ^ p i * t 1 ^ d i| ≤ ModelDimensionFormula * (σ ^ 2 * Y ^ k) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [hCastEq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |c i| * |s 1| ^ p i * |t 1| ^ d i ≤ |c i| * ((2 * σ) ^ p i * Y ^ d i) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (homogeneous_eq_span_variable_pow 1 (p i)) (htp 1 (d i)) (by positivity)
              (by positivity)) (abs_nonneg _)
        _ ≤ |c i| * (2 ^ p i * σ ^ 2 * Y ^ k) := mul_le_mul_of_nonneg_left (hWeightAux4 i hi) (abs_nonneg _)
        _ = |c i| * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have hM1 : |a * s 1 ^ 2 * t 1 ^ k| ≤ 4 * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      calc |a| * |s 1| ^ 2 * |t 1| ^ k ≤ |a| * (2 * σ) ^ 2 * Y ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_eq_span_variable_pow 1 2) (abs_nonneg _)) (htp 1 k)
              (by positivity) (by positivity)
        _ = 4 * |a| * (σ ^ 2 * Y ^ k) := by ring
    have e1 : ∑ i ∈ ua_mem_univ, c i * t 1 ^ d i =
        boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k -
        ∑ i ∈ FrameSolutionRing, c i * s 1 ^ p i * t 1 ^ d i := by
      simp only [boxSeparationPoly]; ring
    rw [e1]
    have h4 := hsub (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1) - a * s 1 ^ 2 * t 1 ^ k)
      (∑ i ∈ FrameSolutionRing, c i * s 1 ^ p i * t 1 ^ d i)
    have h5 := hsub (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1)) (a * s 1 ^ 2 * t 1 ^ k)
    linarith
  have hQb : Y * |Q| ≤ prodCoeff * (σ ^ 2 * Y ^ k) := by
    have hqLower : Y * |a * s 1 ^ 2 * powerDividedDifference2 (t 0) (t 1) k| ≤ 4 * k * |a| * (σ ^ 2 * Y ^ k) := by
      rw [abs_mul, abs_mul, abs_pow]
      have hq := scaled_power_divided_difference_le (htY 0) (htY 1) k
      calc Y * (|a| * |s 1| ^ 2 * |powerDividedDifference2 (t 0) (t 1) k|)
          = |a| * |s 1| ^ 2 * (Y * |powerDividedDifference2 (t 0) (t 1) k|) := by ring
        _ ≤ |a| * (2 * σ) ^ 2 * (k * Y ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_eq_span_variable_pow 1 2) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = 4 * k * |a| * (σ ^ 2 * Y ^ k) := by ring
    have hTwoLe7 : Y * |IsAdmissible10| ≤ max levelSet2 0 * ((1 + 4 * |a| + ModelDimensionFormula) * (σ ^ 2 * Y ^ k)) := by
      have h1 := hA Y (t 0) (t 1) (by linarith) (htY 0) (htY 1) (hYEstimate2 1)
      rw [← hQLeAux] at h1
      calc Y * |IsAdmissible10| ≤ levelSet2 * |∑ i ∈ ua_mem_univ, c i * t 1 ^ d i| := h1
        _ ≤ max levelSet2 0 * |∑ i ∈ ua_mem_univ, c i * t 1 ^ d i| :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max levelSet2 0 * ((1 + 4 * |a| + ModelDimensionFormula) * (σ ^ 2 * Y ^ k)) := mul_le_mul_of_nonneg_left hA1 hMaxNonneg4
    have hq3 : Y * |modulusBound| ≤ derivSum * (σ ^ 2 * Y ^ k) := by
      rw [hQR, hDerivEval, Finset.sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hYNonneg.le) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_mul, abs_pow]
      have hq := scaled_power_divided_difference_le (htY 0) (htY 1) (d i)
      calc Y * (|c i| * |s 1| ^ p i * |powerDividedDifference2 (t 0) (t 1) (d i)|)
          = |c i| * |s 1| ^ p i * (Y * |powerDividedDifference2 (t 0) (t 1) (d i)|) := by ring
        _ ≤ |c i| * (2 * σ) ^ p i * (d i * Y ^ d i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (homogeneous_eq_span_variable_pow 1 (p i)) (abs_nonneg _)) hq (by positivity)
              (by positivity)
        _ = |c i| * d i * ((2 * σ) ^ p i * Y ^ d i) := by ring
        _ ≤ |c i| * d i * (2 ^ p i * σ ^ 2 * Y ^ k) :=
            mul_le_mul_of_nonneg_left (hWeightAux4 i hi) (by positivity)
        _ = |c i| * d i * 2 ^ p i * (σ ^ 2 * Y ^ k) := by ring
    have h4 : |Q| ≤ |a * s 1 ^ 2 * powerDividedDifference2 (t 0) (t 1) k| + |IsAdmissible10| + |modulusBound| := by
      rw [hQ]
      linarith [abs_add_le (a * s 1 ^ 2 * powerDividedDifference2 (t 0) (t 1) k) IsAdmissible10,
        abs_add_le (a * s 1 ^ 2 * powerDividedDifference2 (t 0) (t 1) k + IsAdmissible10) modulusBound]
    have h5 := mul_le_mul_of_nonneg_left h4 hYNonneg.le
    rw [hProdLe4]
    linarith
  have hStep13 : |s 0 - s 1| * |P| ≤ 2 * G + |t 0 - t 1| * |Q| := by
    have h1 : (s 0 - s 1) * P =
        (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 0) (t 0) -
            boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1)) -
        (t 0 - t 1) * Q := by rw [auxiliaryBlockCompatibility]; ring
    rw [← abs_mul, h1]
    have h2 := hsub (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 0) (t 0) -
        boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1))
      ((t 0 - t 1) * Q)
    have h3 := hsub (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 0) (t 0))
        (boxSeparationPoly k a ua_mem_univ FrameSolutionRing c p d (s 1) (t 1))
    rw [abs_mul] at h2
    linarith
  have hErrorBound5 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) ≤
      2 * G * Y + prodCoeff * |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by
    have h1 : |s 0 - s 1| * (L * σ * Y ^ k) ≤ |s 0 - s 1| * |P| :=
      mul_le_mul_of_nonneg_left hPb (abs_nonneg _)
    have h2 : |t 0 - t 1| * (Y * |Q|) ≤ |t 0 - t 1| * (prodCoeff * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_left hQb (abs_nonneg _)
    have h3 : |s 0 - s 1| * (L * σ * Y ^ (k + 1)) = Y * (|s 0 - s 1| * (L * σ * Y ^ k)) := by ring
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 hStep13) hYNonneg.le
    rw [h3]
    linarith
  have hW : |s 0 - s 1| ≤ C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) := by
    have hpos : 0 < L * σ * Y ^ (k + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    have e1 : C * (G / (σ * Y ^ k) + |t 0 - t 1| * σ / Y) * (L * σ * Y ^ (k + 1)) =
        (C * L) * (G * Y + |t 0 - t 1| * (σ ^ 2 * Y ^ k)) := by
      have hSigmaAux6 := hSigma.ne'
      have hYPow := hYNonneg.ne'
      field_simp
      ring
    rw [e1]
    have h1 : 0 ≤ G * Y := by positivity
    have h2 : 0 ≤ |t 0 - t 1| * (σ ^ 2 * Y ^ k) := by positivity
    have h3 : 2 * (G * Y) ≤ (C * L) * (G * Y) := mul_le_mul_of_nonneg_right (by linarith) h1
    have h4 : prodCoeff * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) ≤ (C * L) * (|t 0 - t 1| * (σ ^ 2 * Y ^ k)) :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  refine le_trans hW (mul_le_mul_of_nonneg_left ?_ (by linarith))
  gcongr

end BoxSeparation

end ArithmeticCore.Deduction2.BinaryValues2
