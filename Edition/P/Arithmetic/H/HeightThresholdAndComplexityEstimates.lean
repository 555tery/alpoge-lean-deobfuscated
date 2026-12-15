/- Reading edition
Combines explicit bounds for the height threshold and complexity function to establish a
parameter estimate involving the initial index and auxiliary quantity Q.
-/

import P.Arithmetic.H.HeightBoundReductionFramework

namespace ArithmeticCore.D

theorem combined_bound_dominates (c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) ∧
    Q ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) ∧
    (finiteness_branch_of_auxiliary_results a N d + widthFactor a N d) * (c1 a N d + 1) ≤
        combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d * (J₀ + Q + 1) ∧
    2 * (2 * degreeBound17 a N + 1) * c1 a N d ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results
        widthFactor a N d * (J₀ + Q + 1) := by
  unfold combinedFactorBound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * (J₀ + Q + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (finiteness_branch_of_auxiliary_results a N d + widthFactor a N d) * (c1 a N d + 1) ≤
      (finiteness_branch_of_auxiliary_results a N d + widthFactor a N d + 1) * (c1 a N d + 1) :=
          Nat.mul_le_mul (by omega) le_rfl
      _ = (c1 a N d + 1) * (finiteness_branch_of_auxiliary_results a N d + widthFactor a N d + 1) * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * degreeBound17 a N + 1) * c1 a N d ≤ (c1 a N d + 1) * (4 * degreeBound17 a N + 4) := by nlinarith
      _ = (c1 a N d + 1) * 1 * (4 * degreeBound17 a N + 4) * 1 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem complexity_bound_lower_estimates {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * scaledPrimeThreshold a N d ∧ 1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * scaledPrimeThreshold a N d := by
  unfold scaledPrimeThreshold hCompat8
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hP : 100 * (a * N ^ 2) + 5 ≤ degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5 := by nlinarith
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have hOneLeMax : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ d * (2 * (d + 1) * (degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5)) := Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5) := Nat.mul_le_mul_left _ hP
      _ ≤ 10 * max a d * (2 * (d + 1) * (degreeBound17 a N + 100 * a ^ 2 * N ^ 4 + 5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem height_estimate_of_threshold_bounds (c1 finiteness_branch_of_auxiliary_results widthFactor : ℕ → ℕ →
    ℕ → ℕ) : ParameterArithmeticStatement c1 finiteness_branch_of_auxiliary_results widthFactor := by
  intro a N d J₀ Q ha hN hd X h lx lE hX hPowLe hlo hHi hLast
  obtain ⟨boundExponent, hKAddTwo, hExponentAux, hExponentBound, hFurtherBound, hFinalBound⟩ :=
      combined_bound_dominates c1 finiteness_branch_of_auxiliary_results widthFactor a N d J₀ Q
  obtain ⟨s1, s2⟩ := complexity_bound_lower_estimates ha hN hd
  have hXNonneg : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ combinedFactorBound c1 finiteness_branch_of_auxiliary_results widthFactor a N d *
      (J₀ + Q + 1) → (u : ℝ) * X < h := fun u hu =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hXNonneg) hPowLe
  have e1 := below _ boundExponent
  have e2 := below _ hKAddTwo
  have hAuxBelow := below _ hExponentAux
  have hExponentBelow := below _ hExponentBound
  have hFurtherBelow := below _ hFurtherBound
  have hFinalBelow := below _ hFinalBound
  push_cast at e1 e2 hAuxBelow hExponentBelow hFurtherBelow hFinalBelow
  have hTenALe2 : 10 * a ≤ 10 * max a d := by have := le_max_left a d; omega
  have hTenDLe2 : 10 * d ≤ 10 * max a d := by have := le_max_right a d; omega
  have hComplexityPos : 0 < scaledPrimeThreshold a N d := by unfold scaledPrimeThreshold hCompat8; positivity
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ (d : ℝ) * (scaledPrimeThreshold a N d : ℝ) := by exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤ ((10 * max a d : ℕ) : ℝ) * (scaledPrimeThreshold a N d : ℝ) := by
    exact_mod_cast s2
  have hTenARealLe : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast hTenALe2
  have hTenDRealLe : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by exact_mod_cast hTenDLe2
  have hOneLeCastA : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hOneLeD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hComplexityRealPos : (0 : ℝ) < (scaledPrimeThreshold a N d : ℝ) := by exact_mod_cast hComplexityPos
  have hn1 : ((degreeBound17 a N + 1 : ℕ) : ℝ) = (degreeBound17 a N : ℝ) + 1 := by push_cast; ring
  rw [hn1]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (scaledPrimeThreshold a N d : ℝ)
  set n : ℝ := (degreeBound17 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hNNonneg : 0 ≤ n := Nat.cast_nonneg _
  have hCXNonneg : 0 ≤ c * X := mul_nonneg hc0 hXNonneg
  have hCXAddLt : c * X + X < h := by linarith
  have hHPos : 0 < h := by linarith
  have hTenLeM : 10 ≤ m := by linarith
  have hMHPos : 0 < m * h := mul_pos (by linarith) hHPos
  have hTenHLe : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right hTenLeM hHPos.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨hMHPos, ?_, ?_, ?_, div_nonneg (by linarith) hMHPos.le, div_mul_cancel₀ _ hMHPos.ne', ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · linarith
  · linarith
  · rw [div_le_iff₀ hMHPos]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hMHPos]
    have := mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a)
    have := mul_le_mul_of_nonneg_right hTenARealLe hHPos.le
    linarith
  · have := mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d)
    have := mul_le_mul_of_nonneg_right hTenDRealLe hHPos.le
    linarith
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx := mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h := mul_le_mul_of_nonneg_left hFinalBelow.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have hInvKLeRatio : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ hComplexityRealPos hMHPos]
      have := mul_le_mul_of_nonneg_right key hComplexityRealPos.le
      have := mul_le_mul_of_nonneg_right r1 hHPos.le
      linarith
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((finiteness_branch_of_auxiliary_results a N d : ℝ) + widthFactor a N d) * (1 + c * X) ≤
      ((finiteness_branch_of_auxiliary_results a N d : ℝ) + widthFactor a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤ (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    have hMulLe2 := mul_le_mul_of_nonneg_right r2 hHPos.le
    linarith

end ArithmeticCore.D
