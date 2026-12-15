/- Reading edition
For a weighted perturbation of u³v − rv³ on scaled boxes, expands in v, bounds v-gaps by
u-gaps, and gives a lower bound s³⁶ on the v-derivative where the polynomial is small.
-/

module
public import P.Arithmetic.W.WeightedCubicLeadingTerms

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion

theorem one_le_and_le_pow_six {M s : ℝ} (hM : 0 ≤ M) (hs : 1 + M ≤ s) : 1 ≤ s ∧ M ≤ s ^ 6 := by
  have hs1 : 1 ≤ s := by linarith
  refine ⟨hs1, ?_⟩
  calc M ≤ s := by linarith
    _ = s ^ 1 := (pow_one s).symm
    _ ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)

theorem eval_leading_add (γ : ℕ → ℕ → ℝ) (r u v : ℝ) :
    evalBivariate3 (leadingCoeffs r + γ) u v = u ^ 3 * v - r * v ^ 3 + evalBivariate3 γ u v := by
  rw [eval_bivariate_add, evalCoeffs_leading]

theorem eval_shift_v {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) (u v b : ℝ) :
    evalBivariate3 γ u (v + b) =
      evalBivariate3 γ u v + bivariateTaylorCoeff γ 0 1 u v * b + bivariateTaylorCoeff γ 0 2 u v * b ^ 2 := by
  have hLt03 : bivariateTaylorCoeff γ 0 3 u v = 0 := taylor_coeff_eq_zero_of_weight_lt hγ (by norm_num) u v
  have h := eval_bivariate_add_eq_taylor_sum γ u v 0 b
  rw [add_zero] at h
  rw [h]
  simp [Finset.sum_range_succ, hLt03, taylor_coeff_zero_zero]

theorem v_gap_le_of_u_gap {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ K₂ s₁ : ℝ, 1 ≤ K₂ ∧ 1 ≤ s₁ ∧ ∀ s u₀ v₀ u₁ v₁ : ℝ, s₁ ≤ s → inScaledBox e s u₀ v₀ →
      inScaledBox e s u₁ v₁ → |evalBivariate3 (leadingCoeffs r + γ) u₀ v₀| ≤ s ^ 27 →
      |evalBivariate3 (leadingCoeffs r + γ) u₁ v₁| ≤ s ^ 27 → 1 ≤ |u₁ - u₀| →
        |u₁ - u₀| ≤ s ^ 12 → |v₁ - v₀| ≤ K₂ * |u₁ - u₀| * s ^ 6 := by
  obtain ⟨K₁, hK₁⟩ := cubic_deviation_bound hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hH : HasWeightedDegreeBound (leadingCoeffs r + γ) 54 := (leadingCoeffs_weighted r).add (hγ.mono (by norm_num))
  have hcb : 0 ≤ weightedAbsCoeffSum γ := by
    unfold weightedAbsCoeffSum
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 20 * weightedAbsCoeffSum (leadingCoeffs r + γ) * K ^ 7 := ⟨_, rfl⟩
  have hCNonneg : 0 ≤ C := by
    have : 0 ≤ weightedAbsCoeffSum (leadingCoeffs r + γ) := by
      unfold weightedAbsCoeffSum
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    rw [hC]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ,
      M = (2 * |K₁| + weightedAbsCoeffSum γ * K ^ 7 + weightedAbsCoeffSum γ * K ^ 7 * (2 * K)) / (e ^ 3 / 2) :=
    ⟨_, rfl⟩
  have hSmallE : 0 < e ^ 3 / 2 := by positivity
  have hMBound : 0 ≤ M := by rw [hM]; positivity
  have hMAux2 : M * (e ^ 3 / 2) =
      2 * |K₁| + weightedAbsCoeffSum γ * K ^ 7 + weightedAbsCoeffSum γ * K ^ 7 * (2 * K) := by
    rw [hM]; field_simp
  refine ⟨1 + 2 * (2 + C) / e ^ 3, 1 + M, ?_, by linarith, ?_⟩
  · have : 0 ≤ 2 * (2 + C) / e ^ 3 := by positivity
    linarith
  intro s u₀ v₀ u₁ v₁ hs hb₀ hb₁ hHeightEq hH₁ hA7 ha
  obtain ⟨hs1, hSPow6⟩ := one_le_and_le_pow_six hMBound hs
  obtain ⟨hAux4, hv₀⟩ := inScaledBox.abs_coords_le he hs1 hb₀
  obtain ⟨hu₁, hv₁⟩ := inScaledBox.abs_coords_le he hs1 hb₁
  rw [← hK] at hAux4 hv₀ hu₁ hv₁
  have hφ₀ := hK₁ s u₀ v₀ hs1 hb₀ hHeightEq
  have hφ₁ := hK₁ s u₁ v₁ hs1 hb₁ hH₁
  obtain ⟨huZero2, -, hvZero, -⟩ := id hb₀
  obtain ⟨-, -, hvOneLower, -⟩ := id hb₁
  have hs0 : 0 < s := by linarith
  have hvZeroPos : 0 < v₀ := lt_of_lt_of_le (by positivity) hvZero
  have hvOnePos : 0 < v₁ := lt_of_lt_of_le (by positivity) hvOneLower
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = u₁ ^ 3 - r * (v₁ ^ 2 + v₁ * v₀ + v₀ ^ 2) +
      bivariateTaylorCoeff γ 0 1 u₁ v₀ + bivariateTaylorCoeff γ 0 2 u₁ v₀ * (v₁ - v₀) := ⟨_, rfl⟩
  have hStep17 : evalBivariate3 (leadingCoeffs r + γ) u₁ v₁ - evalBivariate3 (leadingCoeffs r + γ) u₁ v₀ =
      (v₁ - v₀) * Q := by
    have h := eval_shift_v hγ u₁ v₀ (v₁ - v₀)
    have e1 : v₀ + (v₁ - v₀) = v₁ := by ring
    rw [e1] at h
    rw [eval_leading_add, eval_leading_add, h, hQ]
    ring
  have hTaylorYBound : |bivariateTaylorCoeff γ 0 1 u₁ v₀| ≤ weightedAbsCoeffSum γ * K ^ 7 * s ^ 30 := by
    simpa using abs_taylor_coeff_le hγ 0 1 hK1 hs1 hu₁ hv₀
  have hTaylorYYBound : |bivariateTaylorCoeff γ 0 2 u₁ v₀| ≤ weightedAbsCoeffSum γ * K ^ 7 * s ^ 12 := by
    simpa using abs_taylor_coeff_le hγ 0 2 hK1 hs1 hu₁ hv₀
  have hb : |v₁ - v₀| ≤ 2 * K * s ^ 18 := by
    have h0 := abs_le.mp hv₀
    have h1 := abs_le.mp hv₁
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  have hProdBound : bivariateTaylorCoeff γ 0 2 u₁ v₀ * (v₁ - v₀) ≤
      weightedAbsCoeffSum γ * K ^ 7 * s ^ 12 * (2 * K * s ^ 18) := by
    calc _ ≤ |bivariateTaylorCoeff γ 0 2 u₁ v₀ * (v₁ - v₀)| := le_abs_self _
      _ = |bivariateTaylorCoeff γ 0 2 u₁ v₀| * |v₁ - v₀| := abs_mul _ _
      _ ≤ _ := mul_le_mul hTaylorYYBound hb (abs_nonneg _) (by positivity)
  have hu3 : e ^ 3 * s ^ 36 ≤ u₀ ^ 3 := by
    have h0 : 0 ≤ e * s ^ 12 := by positivity
    calc e ^ 3 * s ^ 36 = (e * s ^ 12) ^ 3 := by ring
      _ ≤ u₀ ^ 3 := pow_le_pow_left₀ h0 huZero2 3
  have hVEq : 0 ≤ r * (v₁ * v₀) := by positivity
  have hPhiAux2 : (2 * |K₁| + weightedAbsCoeffSum γ * K ^ 7 + weightedAbsCoeffSum γ * K ^ 7 * (2 * K)) * s ^ 30 ≤
      e ^ 3 / 2 * s ^ 36 := by
    rw [← hMAux2]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (e ^ 3 / 2) * s ^ 30 = e ^ 3 / 2 * (M * s ^ 30) := by ring
      _ ≤ e ^ 3 / 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = e ^ 3 / 2 * s ^ 36 := by ring
  have hKOneLeAbs : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have hQBound3 : Q ≤ -(e ^ 3 / 2 * s ^ 36) := by
    have a0 := le_abs_self (u₀ ^ 3 - r * v₀ ^ 2)
    have a1 := le_abs_self (u₁ ^ 3 - r * v₁ ^ 2)
    have a2 := le_abs_self (bivariateTaylorCoeff γ 0 1 u₁ v₀)
    rw [hQ]
    linarith
  have hAbsQLower : e ^ 3 / 2 * s ^ 36 ≤ |Q| := by
    have := neg_le_abs Q
    linarith
  have hT := abs_line_taylor_remainder_le (N := 1) (L := 1) (m := 0) hH (by norm_num) hK1 le_rfl hs1
    hAux4 hv₀ (by rw [abs_zero]; positivity) ha
  have e1 : u₀ + (u₁ - u₀) = u₁ := by ring
  have e2 : v₀ + 0 * (u₁ - u₀) = v₀ := by ring
  rw [e1, e2, line_taylor_truncation_one] at hT
  have hT' : |evalBivariate3 (leadingCoeffs r + γ) u₁ v₀ - evalBivariate3 (leadingCoeffs r + γ) u₀ v₀| ≤
      C * |u₁ - u₀| * s ^ 42 := by
    refine hT.trans (le_of_eq ?_)
    rw [hC]
    norm_num
  have hPow27 : s ^ 27 ≤ |u₁ - u₀| * s ^ 42 := by
    calc s ^ 27 ≤ s ^ 42 := pow_le_pow_right₀ hs1 (by norm_num)
      _ ≤ |u₁ - u₀| * s ^ 42 := le_mul_of_one_le_left (by positivity) hA7
  have hqAux5 : |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by
    have hdiff : |(v₁ - v₀) * Q| ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := by
      rw [← hStep17, abs_le]
      have p1 := abs_le.mp hH₁
      have p0 := abs_le.mp hHeightEq
      have hAbsBound4 := abs_le.mp hT'
      constructor <;> linarith [p1.1, p1.2, p0.1, p0.2, hAbsBound4.1, hAbsBound4.2]
    rw [abs_mul] at hdiff
    calc |v₁ - v₀| * (e ^ 3 / 2 * s ^ 36) ≤ |v₁ - v₀| * |Q| :=
          mul_le_mul_of_nonneg_left hAbsQLower (abs_nonneg _)
      _ ≤ s ^ 27 + s ^ 27 + C * |u₁ - u₀| * s ^ 42 := hdiff
      _ ≤ (2 + C) * |u₁ - u₀| * s ^ 42 := by linarith
  have hY : 0 < e ^ 3 / 2 * s ^ 36 := by positivity
  have hb' : |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := by
    rw [← le_div_iff₀ hY] at hqAux5
    refine hqAux5.trans (le_of_eq ?_)
    field_simp
  calc |v₁ - v₀| ≤ 2 * (2 + C) / e ^ 3 * |u₁ - u₀| * s ^ 6 := hb'
    _ ≤ (1 + 2 * (2 + C) / e ^ 3) * |u₁ - u₀| * s ^ 6 := by gcongr; linarith

theorem v_derivative_lower_bound {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ s₃ : ℝ, 1 ≤ s₃ ∧ ∀ s u v : ℝ, s₃ ≤ s → inScaledBox e s u v →
      |evalBivariate3 (leadingCoeffs r + γ) u v| ≤ s ^ 27 →
      r * e ^ 2 * s ^ 36 ≤ |bivariateTaylorCoeff (leadingCoeffs r + γ) 0 1 u v| := by
  obtain ⟨K₁, hK₁⟩ := cubic_deviation_bound hγ he r
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 1 / e := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / e := by positivity
    linarith
  have hcb : 0 ≤ weightedAbsCoeffSum γ := by
    unfold weightedAbsCoeffSum
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (|K₁| + weightedAbsCoeffSum γ * K ^ 7) / (r * e ^ 2) := ⟨_, rfl⟩
  have hTailBound : 0 < r * e ^ 2 := by positivity
  have hMBound : 0 ≤ M := by rw [hM]; positivity
  have hMMulEq : M * (r * e ^ 2) = |K₁| + weightedAbsCoeffSum γ * K ^ 7 := by
    rw [hM]; field_simp
  refine ⟨1 + M, by linarith, fun s u v hs hProduct3 hVal2 => ?_⟩
  obtain ⟨hs1, hSPow6⟩ := one_le_and_le_pow_six hMBound hs
  obtain ⟨hu, hWitness⟩ := inScaledBox.abs_coords_le he hs1 hProduct3
  rw [← hK] at hu hWitness
  have hφ := hK₁ s u v hs1 hProduct3 hVal2
  obtain ⟨-, -, hNz2, -⟩ := id hProduct3
  have htc : |bivariateTaylorCoeff γ 0 1 u v| ≤ weightedAbsCoeffSum γ * K ^ 7 * s ^ 30 := by
    simpa using abs_taylor_coeff_le hγ 0 1 hK1 hs1 hu hWitness
  have hVSpec3 : e ^ 2 * s ^ 36 ≤ v ^ 2 := by
    have h0 : 0 ≤ e * s ^ 18 := by positivity
    calc e ^ 2 * s ^ 36 = (e * s ^ 18) ^ 2 := by ring
      _ ≤ v ^ 2 := pow_le_pow_left₀ h0 hNz2 2
  have hAux : (|K₁| + weightedAbsCoeffSum γ * K ^ 7) * s ^ 30 ≤ r * e ^ 2 * s ^ 36 := by
    rw [← hMMulEq]
    have : 0 ≤ s ^ 30 := by positivity
    calc M * (r * e ^ 2) * s ^ 30 = r * e ^ 2 * (M * s ^ 30) := by ring
      _ ≤ r * e ^ 2 * (s ^ 6 * s ^ 30) := by gcongr
      _ = r * e ^ 2 * s ^ 36 := by ring
  have hKOneLeAbs : K₁ * s ^ 30 ≤ |K₁| * s ^ 30 :=
    mul_le_mul_of_nonneg_right (le_abs_self K₁) (by positivity)
  have h3 : r * (e ^ 2 * s ^ 36) ≤ r * v ^ 2 := mul_le_mul_of_nonneg_left hVSpec3 hr.le
  have heq : bivariateTaylorCoeff (leadingCoeffs r + γ) 0 1 u v =
      (u ^ 3 - r * v ^ 2) - 2 * r * v ^ 2 + bivariateTaylorCoeff γ 0 1 u v := by
    rw [taylor_coeff_add, taylor_v_leading]
    ring
  rw [heq]
  refine le_trans ?_ (neg_le_abs _)
  have h1 := le_abs_self (u ^ 3 - r * v ^ 2)
  have h2 := le_abs_self (bivariateTaylorCoeff γ 0 1 u v)
  linarith

end ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion
