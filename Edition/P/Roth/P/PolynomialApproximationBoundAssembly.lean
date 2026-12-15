/- Reading edition
Combines polynomial evaluation identities, Mahler measure estimates, root proximity bounds
and auxiliary height assumptions to establish a derived polynomial approximation bound.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem polynomial_bound_of_mahler_estimates {A : ℕ → ℕ → ℕ → ℕ} (hL : UniformCountingBounds A) (hP :
    PowerVectorHeightBound) (hS : PolynomialEvaluationExpansion)
    (hM : MahlerCoefficientBounds) (hR : EvaluationBoundNearRoot) (hH : EmbeddingHeightBound) (hPairs :
        MahlerRootSeparationBound) (hB : FormHeightAndSupNormLowerBounds) :
    RootApproximationBounds (rootApproximationConstant A) := by
  intro k d t F _ _ hd σ α P hP0 hdeg β hβ hNonzero
  obtain ⟨hM1, hCoeffBound⟩ := hM k P hP0 hdeg
  set M := (P.map (Int.castRingHom ℂ)).mahlerMeasure with hMDef
  have hMPos : 0 < M := by linarith
  obtain ⟨hα0, hAlpha6⟩ := hB.1 F 1 ![α]
  set hh := formHeightWithDiscriminant ![α] with hDef2
  have hLower : 1 ≤ hh := by linarith
  have hkReal : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have he1 : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith
  have hNonneg : (0 : ℝ) ≤ A (k + 1) d t := Nat.cast_nonneg _
  have hcast : (rootApproximationConstant A k d t : ℝ) = (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
    simp only [rootApproximationConstant]; push_cast; ring
  rw [hcast]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hMPowerBound : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) ≤ M ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  by_cases hPa : Polynomial.aeval (σ α) P = 0
  · have hsep := hPairs k P hP0 hdeg (σ α) β hPa hβ (Ne.symm hNonzero)
    refine le_trans ?_ hsep
    apply mul_le_mul _ hMPowerBound (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have : (k : ℝ) * (k + 2) ≤ ((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh := by
      have h1 : (k : ℝ) * (k + 2) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by
        have : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1 := by positivity
      nlinarith
    linarith
  have hsum := hS F σ k α P hdeg
  have hNeZero : ∑ j, σ (powerVector k α j) * (coefficientVector k P j : ℂ) ≠ 0 := hsum ▸ hPa
  have hLin2 := hL (k + 1) d t F hd σ (powerVector k α) (coefficientVector k P) hNeZero
  rw [← hsum] at hLin2
  have hRoot5 := hR k P hdeg (σ α) β hβ
  have hcSpec : coefficientVector k P ≠ 0 := by
    intro h; apply hNeZero; simp [h]
  have hs1 : 1 ≤ intSupNorm (coefficientVector k P) := hB.2 _ _ hcSpec
  obtain ⟨hp0, hph⟩ := hB.1 F (k + 1) (powerVector k α)
  have hPowBound8 := hP F k α
  have hProdSpec : formHeightWithDiscriminant (powerVector k α) ≤ ((k : ℝ) + 1) * hh := by
    have e1 : formHeightWithDiscriminant (powerVector k α) = hh + (formHeight2 (powerVector k α) - formHeight2 ![α]) := by
      simp only [hDef2, formHeightWithDiscriminant]; ring
    rw [e1]
    have : (k : ℝ) * formHeight2 ![α] ≤ k * hh := mul_le_mul_of_nonneg_left (by linarith) hkReal
    nlinarith
  have hHouseBound := hH F σ α
  rw [hd] at hHouseBound
  set diagonalEqualizer := max 1 ‖σ α‖ with hHs
  have hOneLeMax3 : 1 ≤ diagonalEqualizer := le_max_left _ _
  set E : ℝ := ((k + 1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1) with hE
  have hExpPow2 : E = (k : ℝ) + 1 / ((t : ℝ) + 1) := by rw [hE]; push_cast; ring
  have hENonneg : 0 ≤ E := by rw [hExpPow2]; positivity
  have hsup : (2 ^ k * M) ^ (-E) ≤ intSupNorm (coefficientVector k P) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hCoeffBound (by linarith)
  have hTwoK : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : (2 ^ k * M) ^ (-E) = Real.exp (-(k * Real.log 2 * E)) * M ^ (-E) := by
    rw [Real.mul_rpow hTwoK.le hMPos.le, Real.rpow_def_of_pos hTwoK, Real.log_pow]; ring_nf
  have hY : 0 < 2 ^ k * diagonalEqualizer ^ k * M := by positivity
  have key : Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (Real.exp (-(k *
      Real.log 2 * E)) * M ^ (-E))
      ≤ ‖σ α - β‖ * (2 ^ k * diagonalEqualizer ^ k * M) := by
    calc _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (2 ^ k * M) ^ (-E) := by rw [hsplit]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * intSupNorm (coefficientVector k P) ^ (-E) :=
          mul_le_mul_of_nonneg_left hsup (by positivity)
      _ ≤ ‖Polynomial.aeval (σ α) P‖ := hLin2
      _ ≤ ‖σ α - β‖ * 2 ^ k * diagonalEqualizer ^ k * M := hRoot5
      _ = ‖σ α - β‖ * (2 ^ k * diagonalEqualizer ^ k * M) := by ring
  have hMSq : M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M = M ^ (-E) := by
    rw [hExpPow2]
    conv_lhs => rw [show M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M =
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hMPos]; ring_nf
  have hkPowLeTwoH : diagonalEqualizer ^ k ≤ Real.exp ((k : ℝ) * (d * formHeight2 ![α])) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) hHouseBound k
  have hTwoPow5 : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
    rw [← Real.exp_log hTwoK, Real.log_pow]
  have hExp : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      (2 ^ k * diagonalEqualizer ^ k) ≤
      Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
    calc _ ≤ Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (Real.exp (k * Real.log 2) * Real.exp ((k : ℝ) * (d * formHeight2 ![α]))) := by
          rw [hTwoPow5]; gcongr
      _ = Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh) +
            (k * Real.log 2 + (k : ℝ) * (d * formHeight2 ![α]))) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α)) + -(k * Real.log 2 * E)) := by
          apply Real.exp_le_exp.mpr
          have h1 : (A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α) ≤ (A (k + 1) d t : ℝ) * ((k + 1) * hh) :=
            mul_le_mul_of_nonneg_left hProdSpec hNonneg
          have h2 : (k : ℝ) * Real.log 2 * E ≤ k * 1 * (k + 1) := by
            rw [hExpPow2]
            have ha : (k : ℝ) * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hLogTwoLeOne hkReal
            have hb : (k : ℝ) + 1 / ((t : ℝ) + 1) ≤ k + 1 := by linarith
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h3 : (k : ℝ) * (d * formHeight2 ![α]) ≤ k * d * hh := by
            have hc : (d : ℝ) * formHeight2 ![α] ≤ d * hh := mul_le_mul_of_nonneg_left (by linarith) hdNonneg
            have := mul_le_mul_of_nonneg_left hc hkReal
            linarith
          have h4 : (k : ℝ) * Real.log 2 ≤ k := mul_le_of_le_one_right hkReal hLogTwoLeOne
          have h5 : (2 * (k : ℝ) * (k + 2) + 1) ≤ (2 * (k : ℝ) * (k + 2) + 1) * hh :=
            le_mul_of_one_le_right (by positivity) hLower
          have h6 : (k : ℝ) * 1 * (k + 1) + k ≤ 2 * k * (k + 2) + 1 := by
            have := sq_nonneg ((k : ℝ) + 1)
            linarith only [this]
          linarith only [h1, h2, h3, h4, h5, h6]
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E)) := by
          rw [← Real.exp_add]
  have hfin : Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
      M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * (2 ^ k * diagonalEqualizer ^ k * M) ≤ ‖σ α - β‖ * (2 ^ k *
          diagonalEqualizer ^ k * M) := by
    calc _ = (Real.exp (-(((A (k + 1) d t : ℝ) * (k + 1) + k * d + 2 * k * (k + 2) + 1) * hh)) *
          (2 ^ k * diagonalEqualizer ^ k)) * (M ^ (-((k : ℝ) + 1 + 1 / ((t : ℝ) + 1))) * M) := by ring
      _ ≤ (Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * Real.exp (-(k * Real.log 2 * E))) *
          M ^ (-E) := by rw [hMSq]; exact mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = Real.exp (-((A (k + 1) d t : ℝ) * formHeightWithDiscriminant (powerVector k α))) * (Real.exp (-(k *
          Real.log 2 * E)) * M ^ (-E)) := by
          ring
      _ ≤ ‖σ α - β‖ * (2 ^ k * diagonalEqualizer ^ k * M) := key
  exact le_of_mul_le_mul_right hfin hY

end ArithmeticCore.Roth2.Subspace2
