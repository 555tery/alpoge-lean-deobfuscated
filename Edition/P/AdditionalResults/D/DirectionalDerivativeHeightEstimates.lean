/- Reading edition
Combines polynomial evaluation heights, bounds on integer direction coefficients and
explicit growth estimates to derive a conditional estimate for directional derivative
values.
-/

import Mathlib
import P.AdditionalResults.I.IntegralDirectionalDerivativeModel
import P.AdditionalResults.I.IntegralDerivationCoefficientGrowth
import P.AdditionalResults.L.LocalAndGlobalPolynomialHeightBounds
import P.AdditionalResults.H.HeightInvarianceUnderFieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.A CyclicIsogenyBounds.G MvPolynomial NumberField

noncomputable section

lemma log_le_pos_log2 (y : ℝ) : Real.log y ≤ Real.posLog y := by
  rw [Real.posLog]; exact le_max_right _ _

lemma neg_logHeight_le_log_norm {K1 : Type} [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (x : K1) :
    -Height.logHeight₁ x ≤ Real.log ‖ι x‖ := by
  have h := NumberField.logHeight₁_eq (x⁻¹)
  rw [Height.logHeight₁_inv] at h
  set w := InfinitePlace.mk ι
  have hw : w (x⁻¹) = ‖ι x‖⁻¹ := by rw [InfinitePlace.apply, map_inv₀, norm_inv]
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K1, Real.posLog (v x⁻¹) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x⁻¹) ≤ ∑ v : InfinitePlace K1, (v.mult : ℝ) * Real.posLog (v x⁻¹) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K1 => (v.mult : ℝ) * Real.posLog (v x⁻¹))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x⁻¹) ≤ (w.mult : ℝ) * Real.posLog (w x⁻¹) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 := log_le_pos_log2 (w x⁻¹)
  have h5 : Real.log (w x⁻¹) = -Real.log ‖ι x‖ := by rw [hw, Real.log_inv]
  linarith

lemma prepend_one_root_data_eq_comp {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) :
    prependOne (coefficientVector4 l1 r) = coefficientVector4 l1 r ∘ (fun o : Option (Fin 9) => o.elim 0 id) := by
  funext o
  cases o with
  | none => simp [prependOne, coefficientVector4]
  | some j => rfl

lemma logHeight_aeval_le4 {K1 : Type} [Field K1] [NumberField K1] (l1 : K1) (r : Fin 3 → K1)
    (G : MvPolynomial (Fin 9) ℤ) :
    Height.logHeight₁ (aeval (coefficientVector4 l1 r) G) ≤
      G.totalDegree * Height.logHeight (coefficientVector4 l1 r) + Module.finrank ℚ K1 * Real.log (mvPolynomialCoeffNorm G) := by
  have h := CyclicIsogenyBounds.G.polynomial_evaluation_height_bound2 K1 (Fin 9) G (coefficientVector4 l1 r)
  have h2 : Height.logHeight (prependOne (coefficientVector4 l1 r)) ≤ Height.logHeight (coefficientVector4 l1 r) := by
    rw [prepend_one_root_data_eq_comp]; exact Height.logHeight_comp_le _ _
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) G.totalDegree)
  linarith

lemma one_le_N {l : ℂ} (Λ : PeriodData l) : 1 ≤ Λ.N := by
  unfold PeriodData.N
  have hind := (LinearIndependent.pair_iff).1 Λ.L1.indep
  by_contra hN
  have hd : Λ.M.det = 0 := by omega
  rw [Matrix.det_fin_two] at hd
  have hd' : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) = 0 := by exact_mod_cast hd
  have e1 : ((Λ.M 1 1 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 1 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hOmegaOne2, Λ.hM1]; push_cast; linear_combination Λ.L2.ω₁ * hd'
  have e2 : ((Λ.M 1 0 : ℝ) : ℂ) * Λ.L1.ω₁ + ((-(Λ.M 0 0 : ℝ) : ℝ) : ℂ) * Λ.L1.ω₂ = 0 := by
    rw [Λ.hOmegaOne2, Λ.hM1]; push_cast; linear_combination -Λ.L2.ω₂ * hd'
  have r1 := hind (Λ.M 1 1 : ℝ) (-(Λ.M 0 1 : ℝ)) (by simpa [Complex.real_smul] using e1)
  have r2 := hind (Λ.M 1 0 : ℝ) (-(Λ.M 0 0 : ℝ)) (by simpa [Complex.real_smul] using e2)
  have hMZeroZero : Λ.M 0 0 = 0 := by have := r2.2; exact_mod_cast neg_eq_zero.mp this
  have hMZeroOne : Λ.M 0 1 = 0 := by have := r1.2; exact_mod_cast neg_eq_zero.mp this
  have hw : Λ.L1.ω₁ = 0 := by rw [Λ.hOmegaOne2, hMZeroZero, hMZeroOne]; simp
  have := (hind 1 0 (by simp [hw])).1
  exact one_ne_zero this

lemma affineHeight_nonneg {K1 : Type} [Field K1] [NumberField K1] (x : K1) : 0 ≤ CyclicIsogenyBounds.affineHeight2 x := by
  have h := CyclicIsogenyBounds.G.log_height_one_eq_degree_mul_affine K1 x
  have h0 := Height.zero_le_logHeight₁ x
  have hd : (0 : ℝ) < Module.finrank ℚ K1 := by exact_mod_cast Module.finrank_pos
  rw [h] at h0
  by_contra hneg
  have := mul_neg_of_pos_of_neg hd (not_le.mp hneg)
  linarith

lemma parameter_inequality (L d h hNLeR2 lL T : ℝ) (hasDerivAt_weighted_term : 1 ≤ d) (hLBound15 : 1000 * d * h ≤ L) (hh : 26 ≤ h)
    (hLambdaLe9 : 26 * hNLeR2 ≤ h) (hLambdaNonneg5 : 0 ≤ hNLeR2) (hLogLe55 : lL ≤ L) (hLogNonneg21 : 0 ≤ lL) (hT : 0 < T)
    (hL : 46000 ≤ L) :
    3 * T * (d * h) + d * (T * hNLeR2 + 119 * T * lL) < L ^ 2 * T / 4 := by
  have hdPos : 0 < d := by linarith
  have e1 : d * h ≤ L / 1000 := by linarith
  have e2 : 26 * d ≤ L / 1000 := by nlinarith
  have hDLambdaLe : d * hNLeR2 ≤ L / 26000 := by nlinarith
  have hDlLLe : d * lL ≤ d * L := mul_le_mul_of_nonneg_left hLogLe55 hdPos.le
  have hDLLe : d * L ≤ L * L / 26000 := by nlinarith
  have hThreeTLe : 3 * T * (d * h) ≤ 3 * T * (L / 1000) := by nlinarith
  have hExpand : d * (T * hNLeR2 + 119 * T * lL) = T * (d * hNLeR2) + 119 * T * (d * lL) := by ring
  have hTLambdaLe : T * (d * hNLeR2) ≤ T * (L / 26000) := by nlinarith
  have hTlLLe : 119 * T * (d * lL) ≤ 119 * T * (L * L / 26000) := by nlinarith
  have hSumLt : 3 * T * (L / 1000) + T * (L / 26000) + 119 * T * (L * L / 26000) < L ^ 2 * T / 4 := by
    have hTLPos : 0 < T * L := by nlinarith
    nlinarith
  linarith

lemma derivative_order_bounds (ℓ : ℕ) (hEllLarge : 46000 ≤ ℓ) :
    4 * leftKer ℓ ≤ Compat ℓ ∧ Compat ℓ ≤ ℓ ^ 30 ∧ 1 ≤ Compat ℓ := by
  have h1 : 1 ≤ ℓ ^ 14 := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * 10 ^ 5 ≤ ℓ ^ 2 := by nlinarith
  unfold Compat leftKer
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.one_le_pow 14 ℓ (by omega)]
  · calc 2 * 10 ^ 5 * (ℓ ^ 14) ^ 2 ≤ ℓ ^ 2 * (ℓ ^ 14) ^ 2 := Nat.mul_le_mul_right _ h2
      _ = ℓ ^ 30 := by ring
  · nlinarith

lemma direction_nat_abs_sum_le {l : ℂ} (Λ : PeriodData l) (ℓ a T : ℕ) (hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ)
    (ha : a ≤ T) (hT : 1 ≤ T) (hN : 1 ≤ Λ.N) (hℓ : 1 ≤ ℓ) :
    ∑ i, (directionVector2 Λ a i).natAbs ≤ 10 * Λ.N * ℓ * T := by
  have e : ∑ i, (directionVector2 Λ a i).natAbs = (Λ.M 0 0 + a * Λ.M 0 1).natAbs +
      (Λ.M 1 0 + a * Λ.M 1 1).natAbs + 1 + a := by
    simp [directionVector2, Fin.sum_univ_four, Matrix.vecHead, Matrix.vecTail]
  rw [e]
  have a1 : (Λ.M 0 0 + a * Λ.M 0 1).natAbs ≤ (Λ.M 0 0).natAbs + a * (Λ.M 0 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have a2 : (Λ.M 1 0 + a * Λ.M 1 1).natAbs ≤ (Λ.M 1 0).natAbs + a * (Λ.M 1 1).natAbs := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  have hMulZeroOne := Nat.mul_le_mul_left a (hM 0 1)
  have hMulOneOne := Nat.mul_le_mul_left a (hM 1 1)
  have c1 := hM 0 0
  have c2 := hM 1 0
  have hOneLeNl : 1 ≤ Λ.N * ℓ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have : a * (2 * Λ.N * ℓ) ≤ T * (2 * Λ.N * ℓ) := Nat.mul_le_mul_right _ ha
  have h1 : Λ.N * ℓ ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_right _ hT
  have h2 : T ≤ Λ.N * ℓ * T := Nat.le_mul_of_pos_left _ hOneLeNl
  nlinarith

lemma derivative_coeff_growth_le (ℓ N T k S : ℕ) (hEllLarge : 46000 ≤ ℓ) (hN : 1 ≤ N) (hk : k ≤ T)
    (hS : S ≤ 10 * N * ℓ * T) (hD : 4 * leftKer ℓ ≤ T) (hTLe24 : T ≤ ℓ ^ 30) (hStepInput6 : 1 ≤ T) :
    leftKer ℓ ^ 4 * 2 ^ T * (8 * S * (4 * leftKer ℓ + 2 * k)) ^ k ≤ N ^ T * ℓ ^ (119 * T) := by
  have hEllGe : 1 ≤ ℓ := by omega
  have base : 8 * S * (4 * leftKer ℓ + 2 * k) ≤ N * ℓ ^ 62 := by
    have s1 : 8 * S * (4 * leftKer ℓ + 2 * k) ≤ 8 * (10 * N * ℓ * T) * (3 * T) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hS) (by omega)
    have s2 : 8 * (10 * N * ℓ * T) * (3 * T) = 240 * N * ℓ * (T * T) := by ring
    have hTTLe : T * T ≤ ℓ ^ 30 * ℓ ^ 30 := Nat.mul_le_mul hTLe24 hTLe24
    have hScaledLe : 240 * N * ℓ * (T * T) ≤ ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) hTTLe
    have hPowEq : ℓ * N * ℓ * (ℓ ^ 30 * ℓ ^ 30) = N * ℓ ^ 62 := by ring
    omega
  have hb1 : 1 ≤ N * ℓ ^ 62 := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  have p1 : (8 * S * (4 * leftKer ℓ + 2 * k)) ^ k ≤ (N * ℓ ^ 62) ^ T :=
    (Nat.pow_le_pow_left base k).trans (Nat.pow_le_pow_right hb1 hk)
  have p2 : leftKer ℓ ^ 4 ≤ ℓ ^ (56 * T) := by
    unfold leftKer
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hEllGe (by omega)
  have hTwoPowLe : 2 ^ T ≤ ℓ ^ T := Nat.pow_le_pow_left (by omega) T
  calc leftKer ℓ ^ 4 * 2 ^ T * (8 * S * (4 * leftKer ℓ + 2 * k)) ^ k
      ≤ ℓ ^ (56 * T) * ℓ ^ T * (N * ℓ ^ 62) ^ T := Nat.mul_le_mul (Nat.mul_le_mul p2 hTwoPowLe) p1
    _ = N ^ T * ℓ ^ (119 * T) := by ring

lemma one_le_log_six_mul2 (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log (6 * N) := by
  have hOneLeLogSix : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.log 6 ≤ Real.log (6 * N) := Real.log_le_log (by norm_num) (by nlinarith)
  linarith

theorem derivative_estimate_of_matrix_bound (h2g : PeriodMatrixEntryBound) : SmallDirectionalDerivativeVanishes := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hMonicRel hc a ha k hk hkBound
  obtain ⟨lam, hl, hγ⟩ := exists_integral_representation H F a k
  set G := bind₁ lam ((⇑(integralDirectionalDerivation (directionVector2 Λ a)))^[k] (rename firstEmbed F)) with hG
  by_contra hNonzero
  have hL := neg_logHeight_le_log_norm ι (aeval (coefficientVector4 l1 r) G)
  rw [← hγ] at hL
  have hpos : 0 < ‖indicatorWeight Λ F a k‖ := norm_pos_iff.mpr hNonzero
  have hLogNormLe : Real.log ‖indicatorWeight Λ F a k‖ ≤ -(rho2 ℓ * Compat ℓ / 4) := by
    have := Real.log_le_log hpos hkBound
    rwa [Real.log_exp] at this
  have hN := one_le_N Λ
  obtain ⟨hD, hTLe24, hStepInput6⟩ := derivative_order_bounds ℓ H.hEllLarge
  have hM : ∀ i j : Fin 2, (Λ.M i j).natAbs ≤ 2 * Λ.N * ℓ := by
    intro i j
    have h1 := h2g l Λ ℓ K1 ι l1 r H i j
    have h2 : ((Λ.M i j).natAbs : ℝ) = |(Λ.M i j : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h3 : ((Λ.M i j).natAbs : ℝ) ≤ ((2 * Λ.N * ℓ : ℕ) : ℝ) := by
      rw [h2]; push_cast; exact h1
    exact_mod_cast h3
  have hS := direction_nat_abs_sum_le Λ ℓ a (Compat ℓ) hM ha hStepInput6 hN (by have := H.hEllLarge; omega)
  obtain ⟨hCoeffBound, hEvalBound⟩ := substituted_iterate_derivation_bounds (leftKer ℓ) (Compat ℓ) k F hMonicRel hc (directionVector2 Λ a) lam hl
  have hB := derivative_coeff_growth_le ℓ Λ.N (Compat ℓ) k _ H.hEllLarge hN hk.le hS hD hTLe24 hStepInput6
  have hnorm : mvPolynomialCoeffNorm G ≤ Λ.N ^ Compat ℓ * ℓ ^ (119 * Compat ℓ) := hEvalBound.trans hB
  have hG2 := logHeight_aeval_le4 l1 r G
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast hN
  have hEllGe : (1 : ℝ) ≤ ℓ := by have := H.hEllLarge; exact_mod_cast (show 1 ≤ ℓ by omega)
  have hLogNNonneg : 0 ≤ Real.log Λ.N := Real.log_nonneg hN1
  have hLogNonneg21 : 0 ≤ Real.log ℓ := Real.log_nonneg hEllGe
  have hLogGBound : Real.log (mvPolynomialCoeffNorm G) ≤ Compat ℓ * Real.log Λ.N + 119 * Compat ℓ * Real.log ℓ := by
    rcases Nat.eq_zero_or_pos (mvPolynomialCoeffNorm G) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
    · have h1 : (mvPolynomialCoeffNorm G : ℝ) ≤ (Λ.N : ℝ) ^ Compat ℓ * (ℓ : ℝ) ^ (119 * Compat ℓ) := by
        exact_mod_cast hnorm
      have h2 := Real.log_le_log (by exact_mod_cast h0) h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith
  set d := (Module.finrank ℚ K1 : ℝ) with hd
  have hasDerivAt_weighted_term : 1 ≤ d := by
    have : 0 < Module.finrank ℚ K1 := Module.finrank_pos
    rw [hd]; exact_mod_cast this
  have hHeightLe : Height.logHeight (coefficientVector4 l1 r) ≤ d * projective_height_properties l1 Λ.N := by
    have := H.hh
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have hLogHeightNonneg2 := Height.logHeight_nonneg (coefficientVector4 l1 r)
  have hLogLevelBound : 26 * Real.log (6 * Λ.N) ≤ projective_height_properties l1 Λ.N := by
    unfold projective_height_properties; have := affineHeight_nonneg l1; linarith
  have hNBound := one_le_log_six_mul2 Λ.N hN
  have hLambdaLe9 : Real.log Λ.N ≤ Real.log (6 * Λ.N) := Real.log_le_log (by linarith) (by linarith)
  have hLogLe55 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hDegLe : (G.totalDegree : ℝ) ≤ 3 * Compat ℓ := by
    have : G.totalDegree ≤ 3 * Compat ℓ := hCoeffBound.trans (by omega)
    exact_mod_cast this
  have hPos : (0 : ℝ) < Compat ℓ := by exact_mod_cast hStepInput6
  have key := parameter_inequality (ℓ : ℝ) d (projective_height_properties l1 Λ.N) (Real.log Λ.N) (Real.log ℓ) (Compat ℓ) hasDerivAt_weighted_term H.hd
    (by linarith) (by linarith) hLogNNonneg hLogLe55 hLogNonneg21 hPos (by exact_mod_cast H.hEllLarge)
  have c1 : (G.totalDegree : ℝ) * Height.logHeight (coefficientVector4 l1 r) ≤ 3 * Compat ℓ * (d * projective_height_properties l1 Λ.N) :=
    mul_le_mul hDegLe hHeightLe hLogHeightNonneg2 (by positivity)
  have c2 : d * Real.log (mvPolynomialCoeffNorm G) ≤ d * (Compat ℓ * Real.log Λ.N + 119 * Compat ℓ * Real.log ℓ) :=
    mul_le_mul_of_nonneg_left hLogGBound (by linarith)
  have e : rho2 ℓ * Compat ℓ / 4 = (ℓ : ℝ) ^ 2 * Compat ℓ / 4 := by simp [rho2]
  linarith

end

end CyclicIsogenyBounds.PeriodMethod.DirectionalDerivativeArithmetic
