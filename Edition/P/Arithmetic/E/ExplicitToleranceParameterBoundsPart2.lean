/- Reading edition
Defines integer bounds for comparison height, its exponential and reciprocal volume, then
combines their real estimates to derive parameter bounds from tolerance assumptions.
-/

import P.Arithmetic.U.UniformComparisonBoundCriteriaPart2

noncomputable section
namespace ArithmeticCore.E.UniformDimensionBounds
namespace ToleranceParameterEstimates

def auxiliaryScaleBound (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def comparisonHeightBound (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * auxiliaryScaleBound b k + 2 * b)
def hSupportEq (b n k : ℕ) : ℕ := (3 ^ (25 + b) * auxiliaryScaleBound b k ^ (b + 2)) ^ (8 * n ^ 2)
def hSymm (b n k : ℕ) : ℕ := 7 * n * hSupportEq b n k * b * auxiliaryScaleBound b k ^ 3 * comparisonHeightBound b n k ^ 2

theorem scale_bound_eq_explicit_product_add (b n k : ℕ) :
    importedComparisonConstant b n k = 100 * b * n * auxiliaryScaleBound b k ^ 3 * comparisonHeightBound b n k * hSymm b n k ^ (2 * b) + 100 := rfl

theorem even_pair_index_cast (b k : ℕ) : (auxiliaryScaleBound b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold auxiliaryScaleBound; push_cast; ring

theorem comparison_height_bound_cast (b n k : ℕ) : (comparisonHeightBound b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (auxiliaryScaleBound b k : ℝ) + 2 * b) := by
  unfold comparisonHeightBound; push_cast; ring

theorem height_exponential_bound_cast (b n k : ℕ) : (hSupportEq b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (auxiliaryScaleBound b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold hSupportEq; push_cast; ring

theorem inverse_volume_base_bound_cast (b n k : ℕ) : (hSymm b n k : ℝ) =
    7 * n * (hSupportEq b n k : ℝ) * b * (auxiliaryScaleBound b k : ℝ) ^ 3 * (comparisonHeightBound b n k : ℝ) ^ 2 := by
  unfold hSymm; push_cast; ring

theorem comparison_constant_cast (b n k : ℕ) : (importedComparisonConstant b n k : ℝ) =
    100 * b * n * (auxiliaryScaleBound b k : ℝ) ^ 3 * (comparisonHeightBound b n k : ℝ) * (hSymm b n k : ℝ) ^ (2 * b) + 100 := by
  rw [scale_bound_eq_explicit_product_add]; push_cast; ring

theorem regroup_squared_power_product (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem four_factor_mul_pow (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem one_le_even_pair_index_mul_tolerance (hC : errorConstantAndToleranceBounds) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (auxiliaryScaleBound b k : ℝ) * comparisonTolerance b k := by
  have hOneLeB8 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hOneLeCastK : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := even_pair_index_cast b k
  have hENonneg : 0 < (auxiliaryScaleBound b k : ℝ) := by rw [hE]; positivity
  generalize hCDef10 : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have hCNonneg : 0 ≤ C := hc0.trans hc1
  have hCastKNonneg : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg hCNonneg hCastKNonneg) hCastKNonneg]
  have h1 : 100 * ((b:ℝ) + 1) ≤ auxiliaryScaleBound b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (errorConstant b * k + 1) ≤ auxiliaryScaleBound b k := by
    rw [hE]
    calc (k:ℝ) * (errorConstant b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (errorConstant b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 hCastKNonneg])
  have heq : comparisonTolerance b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (errorConstant b * k + 1))) := rfl
  have hRecipLe : 1 / (auxiliaryScaleBound b k : ℝ) ≤ comparisonTolerance b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ hENonneg]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ hENonneg] at hRecipLe; linarith

theorem comparison_height_and_exp_bounds {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (hOneLeEe : 1 ≤ E * e) :
    20 ≤ comparisonHeight b n e ∧ comparisonHeight b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (comparisonHeight b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have hOneLeB8 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hInvLeE : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have hOneLeInvE : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have hLogInvELe : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hLogInvENonneg : 0 ≤ Real.log (1 / e) := Real.log_nonneg hOneLeInvE
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have hLogThreeNonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : comparisonHeight b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have hExpSumLe : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize hLDef5 : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA hExpSumLe
  have hLNonneg : 0 ≤ L := by
    rw [← hLDef5]; exact add_nonneg (mul_nonneg (by positivity) hLogInvENonneg) (mul_nonneg (by positivity) hLogThreeNonneg)
  have hLLe : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left hLogInvELe (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left hLogThreeLeTwo (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← hLDef5]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have hFiveLeMax : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have hMaxSqLe : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt hLNonneg]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : comparisonHeight b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hMaxSqLe (by positivity)
    calc Real.exp (comparisonHeight b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExpSumLe _

theorem one_le_scaled_volume_lower_bound {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeEe : 1 ≤ E * e)
    (hTaylorXX : 20 ≤ comparisonHeight b n e) (hBound13 : comparisonHeight b n e ≤ Ab) (hOneLe45 : 1 ≤ H * Real.exp (-(comparisonHeight b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * volumeLowerBound b n e := by
  have hOneLeB8 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [volumeLowerBound, gaussianMassFactor, comparisonStep]
  generalize hADef5 : comparisonHeight b n e = A at hTaylorXX hBound13 hOneLe45 ⊢
  generalize hZDef5 : Real.exp (-A ^ 2 / 2) = Z at hOneLe45 ⊢
  have hAPos7 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hNonneg6 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hnNonneg : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ hOneLe45) (one_le_pow₀ hOneLeEe)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ hAPos7]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := four_factor_mul_pow _ _ _ _ b

theorem inverse_volume_ratio_le {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (hOneLeEe : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (hTaylorXX : 20 ≤ comparisonHeight b n e) (hBound13 : comparisonHeight b n e ≤ Ab) (hOneLe45 : 1 ≤ H * Real.exp (-(comparisonHeight b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (gaussianMassFactor b n e * (e * comparisonStep b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have hOneLeB8 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [gaussianMassFactor, comparisonStep]
  generalize hADef5 : comparisonHeight b n e = A at hTaylorXX hBound13 hOneLe45 ⊢
  generalize hZDef5 : Real.exp (-A ^ 2 / 2) = Z at hOneLe45 ⊢
  have hZPos : 0 < Z := by rw [← hZDef5]; exact Real.exp_pos _
  have hAPos7 : 0 < A := by linarith
  have hOneLeAb : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hNonneg6 : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hnNonneg : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    regroup_squared_power_product _ _ _ _ _ b
  have hScaledSqProduct : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, hScaledSqProduct]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeEe) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ hOneLe45) (one_le_pow₀ hOneLeEe)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ hAPos7]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ hOneLeB8)) (one_le_pow₀ hE)) (one_le_pow₀ hOneLeAb)
  rw [div_le_iff₀ hD]
  have hOneLe12 : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 hOneLe12
  linarith

end ToleranceParameterEstimates

set_option maxHeartbeats 1000000 in
open ToleranceParameterEstimates in
theorem parameter_bounds_of_tolerance : toleranceToParameterBounds := by
  intro hC b n k hb hn hk
  have hOneLeB8 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have hOneLeEe := one_le_even_pair_index_mul_tolerance hC hb hk
  generalize hEDef14 : (auxiliaryScaleBound b k : ℝ) = E at hOneLeEe
  have hENonneg : (0:ℝ) ≤ E := by rw [← hEDef14]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg hENonneg (sub_nonneg.2 he1)]
  obtain ⟨hTaylorXX, hBound13, hEstimate⟩ := comparison_height_and_exp_bounds hb hn he0 he1 hOneLeEe
  have hBnkEstimate := comparison_height_bound_cast b n k
  have hBnkBound := height_exponential_bound_cast b n k
  have hBnkAux := inverse_volume_base_bound_cast b n k
  have hF := comparison_constant_cast b n k
  rw [hEDef14] at hBnkEstimate hBnkBound hBnkAux hF
  rw [← hBnkEstimate] at hBound13
  rw [← hBnkBound] at hEstimate
  generalize (comparisonHeightBound b n k : ℝ) = Ab at hBound13 hBnkEstimate hBnkAux hF
  generalize (hSupportEq b n k : ℝ) = H at hEstimate hBnkBound hBnkAux
  generalize (hSymm b n k : ℝ) = Y at hBnkAux hF
  generalize (importedComparisonConstant b n k : ℝ) = F at hF ⊢
  generalize he : comparisonTolerance b k = e at *
  have hAPos7 : 0 < comparisonHeight b n e := by linarith
  have hOneLeAb : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (comparisonHeight b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans hEstimate
  have hOneLe45 : 1 ≤ H * Real.exp (-(comparisonHeight b n e) ^ 2 / 2) := by
    have h0 : Real.exp (comparisonHeight b n e ^ 2 / 2) * Real.exp (-(comparisonHeight b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show comparisonHeight b n e ^ 2 / 2 + -(comparisonHeight b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right hEstimate (Real.exp_pos _).le
  have hCombinedEstimate := one_le_scaled_volume_lower_bound hb hn he0 hOneLeEe hTaylorXX hBound13 hOneLe45
  have hx := inverse_volume_ratio_le hb hn he0 hOneLeEe hE hH hTaylorXX hBound13 hOneLe45
  rw [← hBnkAux] at hCombinedEstimate hx
  have hY : 1 ≤ Y := by
    rw [hBnkAux]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) hOneLeB8)
      (one_le_pow₀ hE)) (one_le_pow₀ hOneLeAb)
  have hOneLeYPowB : 1 ≤ Y ^ b := one_le_pow₀ hY
  have hOneLeYPowTwoB : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have hOneLe12 : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le hOneLeB8 hnR
  have hOneLeESq : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have hOneLeECube : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have hAbLeM : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLe12 hOneLeECube) hOneLeYPowTwoB)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLe12 hOneLeESq) hOneLeYPowTwoB)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hOneLe12 hOneLeECube) hOneLeAb) hOneLeYPowB)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hOneLe12 hOneLeYPowTwoB)
  have hScaledESqLeM : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE hOneLeAb)
  have hOneLeRatio4 : 1 ≤ Ab / comparisonHeight b n e := by rw [le_div_iff₀ hAPos7]; linarith
  have hEDivLeOne : e / comparisonHeight b n e ≤ 1 := by rw [div_le_iff₀ hAPos7]; linarith
  have hEDivNonneg : 0 ≤ e / comparisonHeight b n e := by positivity
  have hProdLeOne2 : e * (e / comparisonHeight b n e) ≤ 1 := (mul_le_of_le_one_left hEDivNonneg he1).trans hEDivLeOne
  have hProdNonneg8 : 0 ≤ e * (e / comparisonHeight b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / comparisonHeight b n e) * (E * e) := one_le_mul_of_one_le_of_one_le hOneLeRatio4 hOneLeEe
      _ = Ab * E * (e / comparisonHeight b n e) := by ring
      _ ≤ F * (e / comparisonHeight b n e) := mul_le_mul_of_nonneg_right (by linarith) hEDivNonneg
  · have hFactorNonneg : 0 ≤ volumeLowerBound b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * volumeLowerBound b n e :=   hCombinedEstimate
      _ = (2 * Y ^ b) * (volumeLowerBound b n e /    2) := by ring
      _ ≤ F * (volumeLowerBound b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : scaleThreshold b n e = max 3 (8 / (e * (e * (e / comparisonHeight b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have hOneLeMulCube := one_le_mul_of_one_le_of_one_le hOneLeRatio4 (one_le_pow₀ (n := 3) hOneLeEe)
      calc (8:ℝ) ≤ 8 * ((Ab / comparisonHeight b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / comparisonHeight b n e))) := by ring
        _ ≤ F * (e * (e * (e / comparisonHeight b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : radiusThreshold b n e = max 2 (|comparisonRadius b n e + e * (e / comparisonHeight b n e)| + 2) := rfl
      have hr : comparisonRadius b n e = max (5 * comparisonStep b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (gaussianMassFactor b n e * (e * comparisonStep b n e) ^ b)))) := rfl
      have hScaledESqNonneg : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (gaussianMassFactor b n e * (e * comparisonStep b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [hScaledESqNonneg]))
          _ = _ := Real.sqrt_sq (by linarith)
      have hRatioLeOne : comparisonStep b n e ≤ 1 := by unfold comparisonStep; exact hEDivLeOne
      have hMaxNonneg : 0 ≤ comparisonRadius b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : comparisonRadius b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg hMaxNonneg hProdNonneg8)]
      linarith

end ArithmeticCore.E.UniformDimensionBounds
