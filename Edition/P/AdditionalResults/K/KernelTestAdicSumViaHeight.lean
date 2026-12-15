/- Reading edition
Combines finite place logarithmic estimates with height bounds for linear coordinate
changes to derive the normalized kernel test adic sum bound.
-/

import Mathlib
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.SpecializationNorm

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E Height

noncomputable section

theorem sum_log_inv_adic_le_log_height (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (b : F) : ∑ w ∈ S, Real.log (Core.adicAbs2 w b)⁻¹ ≤ Height.logHeight₁ b := by
  have h := CyclicIsogenyBounds.G.finite_place_log_sum_bound F (S.map FinitePlace.equivHeightOneSpectrum.symm.toEmbedding) b
  rw [Finset.sum_map] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun w _ => ?_) h
  simp [Core.adicAbs2, FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

theorem mul_log_inv_adic_le_of_pow_bound (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (b t : F)
    (T : ℕ) (hT : 1 ≤ T) (hb : b ≠ 0) (h : Core.adicAbs2 w b ≤ Core.adicAbs2 w t ^ T) :
    (T : ℝ) * Real.log (Core.adicAbs2 w t)⁻¹ ≤ Real.log (Core.adicAbs2 w b)⁻¹ := by
  have hAbsPos : 0 < Core.adicAbs2 w b := AbsoluteValue.pos _ hb
  have hAbsTPos : 0 < Core.adicAbs2 w t := by
    by_contra hc
    have h0 : Core.adicAbs2 w t = 0 := le_antisymm (not_lt.mp hc) (AbsoluteValue.nonneg _ _)
    rw [h0, zero_pow (by omega)] at h
    linarith
  rw [Real.log_inv, Real.log_inv, mul_neg, neg_le_neg_iff, ← Real.log_pow]
  exact Real.log_le_log hAbsPos h


theorem joint_height_coordinates_eq_reindex {F : Type} [Field F] (y q : Fin 5 → F) :
    Core.jointHeightCoordinates y q = prependOne (jInvariantFromQR y q) ∘ finSuccEquiv 10 := by
  funext k
  fin_cases k <;> rfl

theorem log_height_linear_substitution_le (F : Type) [Field F] [NumberField F] (x ξ : Fin 10 → F)
    (L : Fin 10 → MvPolynomial (Fin 10) ℤ) (B : ℕ) (hB : 1 ≤ B) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hN : ∀ i, mvPolynomialCoeffNorm (L i) ≤ B) (hξ : ∀ i, ξ i = aeval x (L i)) :
    logHeight (prependOne ξ) ≤ logHeight (prependOne x) + (Module.finrank ℚ F : ℝ) * Real.log B := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hInfPlaceBound : ∀ v : InfinitePlace F,
      (⨆ o, v (prependOne ξ o)) ≤ (B : ℝ) * ⨆ o, v (prependOne x o) := by
    intro v
    have hM := HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) x
    refine HeightEstimates12.iSup_prependOne_le (fun z => v z) (map_one v) ξ _
      (one_le_mul_of_one_le_of_one_le hB' hM) (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (mvPolynomialCoeffNorm (L i) : ℝ) * (⨆ o, v (prependOne x o)) ^ (L i).totalDegree :=
          HeightEstimates12.aeval_abs_le_coeffNorm_mul_pow v.val (fun z => (HeightEstimates12.infinitePlace_intCast_eq_abs v z).le) x _ hM
            (fun i => HeightEstimates12.apply_le_iSup_prependOne (fun z => v z) x i) (L i)
      _ ≤ (B : ℝ) * (⨆ o, v (prependOne x o)) ^ 1 := by
          gcongr
          · exact_mod_cast hN i
          · exact hL i
      _ = _ := by rw [pow_one]
  have hFinPlaceBound : ∀ v : FinitePlace F, (⨆ o, v (prependOne ξ o)) ≤ ⨆ o, v (prependOne x o) := by
    intro v
    have hM := HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) x
    refine HeightEstimates12.iSup_prependOne_le (fun z => v z) (map_one v) ξ _ hM (fun i => ?_)
    show v (ξ i) ≤ _
    rw [hξ i]
    calc v (aeval x (L i)) ≤ (⨆ o, v (prependOne x o)) ^ (L i).totalDegree :=
          HeightEstimates12.aeval_nonarchimedean_le_pow v.val (HeightEstimates12.finitePlace_isNonarchimedean2 v) (fun z => HeightEstimates12.finitePlace_intCast_le_one v z) x _ hM
            (fun i => HeightEstimates12.apply_le_iSup_prependOne (fun z => v z) x i) (L i)
      _ ≤ (⨆ o, v (prependOne x o)) ^ 1 := pow_le_pow_right₀ hM (hL i)
      _ = _ := pow_one _
  have hBPos : (0 : ℝ) < B := by linarith
  have hHeightBound : mulHeight (prependOne ξ) ≤ (B : ℝ) ^ Module.finrank ℚ F * mulHeight (prependOne x) := by
    rw [NumberField.mulHeight_eq (HeightEstimates12.prependOne_ne_zero ξ),
      NumberField.mulHeight_eq (HeightEstimates12.prependOne_ne_zero x)]
    have hA : ∏ v : InfinitePlace F, (⨆ o, v (prependOne ξ o)) ^ v.mult ≤
        (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (prependOne x o)) ^ v.mult := by
      calc _ ≤ ∏ v : InfinitePlace F, ((B : ℝ) * ⨆ o, v (prependOne x o)) ^ v.mult := by
            apply Finset.prod_le_prod₀
            · intro v _
              exact pow_nonneg (zero_le_one.trans (HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) ξ)) _
            · intro v _
              exact pow_le_pow_left₀
                (zero_le_one.trans (HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) ξ)) (hInfPlaceBound v) _
        _ = _ := by
            simp_rw [mul_pow]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    have hF : ∏ᶠ v : FinitePlace F, (⨆ o, v (prependOne ξ o)) ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (prependOne x o)) :=
      HeightEstimates12.finprod_mono_of_one_le (fun v => HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) ξ)
        hFinPlaceBound (HeightEstimates12.hasFiniteMulSupport_iSup_prependOne x)
    have h0 : 0 ≤ ∏ᶠ v : FinitePlace F, (⨆ o, v (prependOne ξ o)) :=
      finprod_nonneg (fun v => zero_le_one.trans (HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) ξ))
    have h1 : 0 ≤ (B : ℝ) ^ Module.finrank ℚ F * ∏ v : InfinitePlace F, (⨆ o, v (prependOne x o)) ^ v.mult :=
      mul_nonneg (pow_nonneg hBPos.le _) (Finset.prod_nonneg fun v _ =>
        pow_nonneg (zero_le_one.trans (HeightEstimates12.one_le_iSup_prependOne (fun z => v z) (map_one v) x)) _)
    calc _ ≤ _ := mul_le_mul hA hF h0 h1
      _ = _ := by ring
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight]
  calc Real.log (mulHeight (prependOne ξ))
      ≤ Real.log ((B : ℝ) ^ Module.finrank ℚ F * mulHeight (prependOne x)) :=
        Real.log_le_log (mulHeight_pos _) hHeightBound
    _ = _ := by
        rw [Real.log_mul (pow_pos hBPos _).ne' (mulHeight_pos _).ne', Real.log_pow]
        ring

theorem totalDegree_le_one_of_homogeneous (P : MvPolynomial (Fin 10) ℤ) (h : P.IsHomogeneous 1) :
    P.totalDegree ≤ 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · exact (h.totalDegree hP).le

theorem log_two_pow_le (n : ℕ) : Real.log ((2 ^ n : ℕ) : ℝ) ≤ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end

end CyclicIsogenyBounds.X.SpecializationNorm

namespace CyclicIsogenyBounds.X

open MvPolynomial NumberField IsDedekindDomain CyclicIsogenyBounds.G CyclicIsogenyBounds.E Height

theorem kernel_test_adic_sum_bound : KernelTestAdicSumBound := by
  intro F _ _ y q ξ δ lam mu hLP hLamBound K hDOnePos T' auxPoly S hK1 hDeltaMul hD0 hT' hHomogMonic hCx hPowNe hS
  have hRankPos : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hOneLeT : 1 ≤ T' := by
    rw [hT']
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hPolyNe : auxPoly ≠ 0 := by
    rintro rfl
    exact hPowNe (by simp)
  have h1 : (T' : ℝ) * ∑ w ∈ S, Real.log (Core.adicAbs2 w (q 0 - y 0))⁻¹ ≤
      Height.logHeight₁ (aeval ξ auxPoly) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun w hw => SpecializationNorm.mul_log_inv_adic_le_of_pow_bound F w _ _ T' hOneLeT hPowNe (hS w hw)).trans
      (SpecializationNorm.sum_log_inv_adic_le_log_height F S _)
  have h2 := CyclicIsogenyBounds.G.polynomial_evaluation_height_bound2 F (Fin 10) auxPoly ξ
  have hnorm : Real.log (mvPolynomialCoeffNorm auxPoly) ≤ (degreeBound22 δ : ℝ) := by
    have hNormBound := HeightEstimates12.one_le_mvPolynomialCoeffNorm auxPoly hPolyNe
    calc Real.log (mvPolynomialCoeffNorm auxPoly) ≤ Real.log ((2 ^ degreeBound22 δ : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hCx.2)
      _ ≤ _ := SpecializationNorm.log_two_pow_le _
  have hξ : ∀ i, ξ i = aeval (jInvariantFromQR y q) (mu i) := by
    intro i
    have h := congrArg (aeval ξ) (hLP.2.2.1 i)
    rw [aeval_X, aeval_bind₁] at h
    rw [show (fun j => aeval ξ (lam j)) = jInvariantFromQR y q from funext hLamBound] at h
    exact h.symm
  have h3 := SpecializationNorm.log_height_linear_substitution_le F (jInvariantFromQR y q) ξ mu (2 ^ (δ ^ 2)) Nat.one_le_two_pow
    (fun i => SpecializationNorm.totalDegree_le_one_of_homogeneous _ (hLP.2.1 i).1) (fun i => (hLP.2.1 i).2) hξ
  have hLogHeightEq : Height.logHeight (Core.jointHeightCoordinates y q) = Height.logHeight (prependOne (jInvariantFromQR y q)) := by
    rw [SpecializationNorm.joint_height_coordinates_eq_reindex, logHeight_comp_equiv]
  have hδ1 : 1 ≤ δ := le_trans hK1 hDeltaMul
  have hLogLeTheta : Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) ≤ (degreeBound22 δ : ℝ) := by
    refine (SpecializationNorm.log_two_pow_le _).trans ?_
    have : δ ^ 2 ≤ degreeBound22 δ := by
      unfold degreeBound22
      exact Nat.pow_le_pow_right hδ1 (by omega)
    exact_mod_cast this
  have hLogHeightNonneg := logHeight_nonneg (prependOne ξ)
  have hTotalDegLe : (auxPoly.totalDegree : ℝ) ≤ hDOnePos := by exact_mod_cast hHomogMonic
  set sumLog := ∑ w ∈ S, Real.log (Core.adicAbs2 w (q 0 - y 0))⁻¹ with hI0
  set H := Height.logHeight (Core.jointHeightCoordinates y q) with hH
  set d := (Module.finrank ℚ F : ℝ) with hd
  set theta := (degreeBound22 δ : ℝ) with hΘ
  set hx := logHeight (prependOne ξ) with hhx
  set logTwoPow := Real.log ((2 ^ (δ ^ 2) : ℕ) : ℝ) with hLUpper
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hOneLeD : (1 : ℝ) ≤ hDOnePos := by exact_mod_cast hD0
  have hTCast : (T' : ℝ) = K * hDOnePos := by rw [hT']; push_cast; ring
  have hThetaNonneg : 0 ≤ theta := Nat.cast_nonneg _
  have e1 : (auxPoly.totalDegree : ℝ) * hx ≤ hDOnePos * hx := mul_le_mul_of_nonneg_right hTotalDegLe hLogHeightNonneg
  have e2 : (hDOnePos : ℝ) * hx ≤ hDOnePos * (H + d * theta) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have : d * logTwoPow ≤ d * theta := mul_le_mul_of_nonneg_left hLogLeTheta hRankPos.le
    linarith
  have hMulLe : d * Real.log (mvPolynomialCoeffNorm auxPoly) ≤ d * theta := mul_le_mul_of_nonneg_left hnorm hRankPos.le
  have key : (K : ℝ) * hDOnePos * sumLog ≤ hDOnePos * H + hDOnePos * (d * theta) + d * theta := by
    rw [← hTCast]
    linarith
  have hDMulLe : (hDOnePos : ℝ) * (d * theta) ≤ K * hDOnePos * (d * theta) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hLeKDMul : d * theta ≤ K * hDOnePos * (d * theta) := by
    have : (1 : ℝ) ≤ K * hDOnePos := by nlinarith
    nlinarith [mul_nonneg hRankPos.le hThetaNonneg]
  rw [← Finset.sum_div]
  have hK0 : (0 : ℝ) < K := by linarith
  have hDPos : (0 : ℝ) < hDOnePos := by linarith
  have hdiff : sumLog / d - (H / d / K + 2 * theta) =
      (K * hDOnePos * sumLog - (hDOnePos * H + 2 * (K * hDOnePos * (d * theta)))) / (d * K * hDOnePos) := by
    field_simp
  have : (K * hDOnePos * sumLog - (hDOnePos * H + 2 * (K * hDOnePos * (d * theta)))) / (d * K * hDOnePos) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

end CyclicIsogenyBounds.X
