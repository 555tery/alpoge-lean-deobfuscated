/- Reading edition
Bounds logarithms of factorials and several numerical coefficients to derive the explicit
κ34 estimate for the product of successive minima from a preliminary bound.
-/

module
public import P.Roth.M.MixedEmbeddingSuccessiveMinima
public import P.Roth.E.ExplicitConstantDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Finset

private theorem log_natCast_le (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_factorial_le_sq (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_natCast_le m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem successive_minima_constant_bounds (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ formParameterBound n R d ∧ d * n ≤ formParameterBound n R d ∧
      n ≤ formParameterBound n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ formParameterBound n R d ∧
      (d * d + d * R ^ n) * n ≤ formParameterBound n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : formParameterBound n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have hDLeSuccSq : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have hDMulSumSuccLe : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hDLeSuccSq (by omega)
  have hDMulSumLe : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul hDLeSuccSq (by omega)
  have hDMulAddFiveLe : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans hDLeSuccSq (Nat.le_mul_of_pos_right _ (by omega))
  have hSuccSqProdLeQ : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulAddFiveLe hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ hSuccSqProdLeQ
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulSumSuccLe hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hDMulSumLe hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem successive_minima_product_bound3 (hP : PermutedCoordinateBound2) : SuccessiveMinimaProductBound formParameterBound := by
  intro n R d K _ _ hd L h₁ hL hh T fI fF hF a b x lam hS
  have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ discriminantHeight K h₁ := by unfold discriminantHeight; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : placeWeightSum (Scheme2.ofPlacewiseRows L T fI fF) a b = 0 := by simp [placeWeightSum]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hDetNe : ∀ w, ((Scheme2.ofPlacewiseRows L T fI fF).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (fI w i) j)).mp (hF.1 w))).ne_zero
  have hLamPos := successiveMinima_pos _ a b x lam hS hDetNe
  have hLamProdPos : 0 < ∏ j, lam j := prod_pos fun j _ => hLamPos j
  have hPlaceFactorPos : ∀ v : FinitePlace K, 0 < placeNorm2 v := fun v => lt_trans one_pos (one_lt_residue_field_size2 v)
  have hPlaceProdPos : 0 < ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (hPlaceFactorPos v) _
  have hLogPlaceProd : Real.log (∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeNorm2 v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (hPlaceFactorPos v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (hPlaceFactorPos v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : placeWeightSum (Scheme2.ofPlacewiseRows L T fI fF) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i) := by
    rw [hLogPlaceProd]; rfl
  have hSchemeAux := det_prod_le_of_successive_minima_family (Scheme2.ofPlacewiseRows L T fI fF) a b x lam hS
  have hSchemeBound := one_le_mul_selected_forms_det_prod L h₁ hL hh T fI fF hF
  rw [hd] at hSchemeAux hSchemeBound
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hPlaceProdLe : ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((Scheme2.ofPlacewiseRows L T fI fF).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((Scheme2.ofPlacewiseRows L T fI fF).fin v).det)) *
            ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i := le_mul_of_one_le_left hPlaceProdPos.le hSchemeBound
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((Scheme2.ofPlacewiseRows L T fI fF).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((Scheme2.ofPlacewiseRows L T fI fF).fin v).det) *
              ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSchemeAux
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have hProdAux := successive_minima_product_le hP (Scheme2.ofPlacewiseRows L T fI fF) a b x lam hS hDetNe
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at hProdAux
  set P := ∏ j, lam j with hPEq
  set NT := ∏ v ∈ T, ∏ i, placeNorm2 v ^ a v i with hNT
  set weightedSum := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with hSAux2
  set logAbsDiscr := Real.log |(discr K : ℝ)| with hLocalAux2
  set F := (n.factorial : ℝ) with hFDef
  set factorialExp := F * Real.exp (n * h₁) with hHStep
  set c0 : ℝ := 2 * n * 2 ^ n with hc0Def
  set dnFactorial := ((d * n).factorial : ℝ) with hFactorialDef
  set expFactorPow := (2 * n * Real.exp h₁) ^ (d * n) with hDef
  set sqrtDiscrPow := Real.sqrt |(discr K : ℝ)| ^ n with hSqrtDef
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < dnFactorial := by rw [hFactorialDef]; exact_mod_cast Nat.factorial_pos _
  have hExpFactorPowPos : 0 < expFactorPow := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have hSqrtDiscrPowPos : 0 < sqrtDiscrPow := pow_pos hsq n
  have hFactorialExpPos : 0 < factorialExp := mul_pos hF0 (Real.exp_pos _)
  have hPowDivLe : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow) := by
    have h := hProdAux
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have hPPowLe : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at hPowDivLe
  have hR1 : 0 < Real.exp (-weightedSum) * (dnFactorial * expFactorPow) := mul_pos (Real.exp_pos _) (mul_pos hFa hExpFactorPowPos)
  have hNTMulDiscrPos : 0 < NT * sqrtDiscrPow := mul_pos hPlaceProdPos hSqrtDiscrPowPos
  have hLogBoundEq : Real.log ((c0 ^ n) ^ d * (Real.exp (-weightedSum) * (dnFactorial * expFactorPow) * (NT * sqrtDiscrPow))) =
      Real.log ((c0 ^ n) ^ d) + -weightedSum + Real.log dnFactorial + Real.log expFactorPow + Real.log NT + Real.log sqrtDiscrPow := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 hNTMulDiscrPos).ne',
      Real.log_mul hR1.ne' hNTMulDiscrPos.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa hExpFactorPowPos).ne',
      Real.log_exp, Real.log_mul hFa.ne' hExpFactorPowPos.ne', Real.log_mul hPlaceProdPos.ne' hSqrtDiscrPowPos.ne']
    ring
  have hLogConstPow : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have hLogExpFactorPow : Real.log expFactorPow = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [hDef, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have hLogSqrtDiscrPow : Real.log sqrtDiscrPow = n * (logAbsDiscr / 2) := by
    rw [hSqrtDef, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have hLogPPowLe := Real.log_le_log (pow_pos hLamProdPos d) hPPowLe
  rw [Real.log_pow, hLogBoundEq, hLogConstPow, hLogExpFactorPow, hLogSqrtDiscrPow] at hLogPPowLe
  have hFactorialPowExpPos : 0 < F ^ d * Real.exp weightedSum := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp weightedSum * P ^ d := mul_pos hFactorialPowExpPos (pow_pos hLamProdPos d)
  have hLogNTLe := Real.log_le_log hPlaceProdPos hPlaceProdLe
  rw [Real.log_mul (pow_pos hFactorialExpPos _).ne' hL2.ne', Real.log_pow, Real.log_mul hFactorialPowExpPos.ne'
      (pow_pos hLamProdPos d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, hHStep, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hLogNTLe
  push_cast at hLogNTLe
  have hLogFLeSq : Real.log F ≤ (n : ℝ) ^ 2 := log_factorial_le_sq n
  have hLogDnFactorialLeSq : Real.log dnFactorial ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_factorial_le_sq (d * n)
    push_cast at this
    exact this
  have hLogTwoNLe : Real.log (2 * n) ≤ 2 * n := by
    have := log_natCast_le (2 * n)
    push_cast at this
    exact this
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hLogConstLeThreeN : Real.log c0 ≤ 3 * n := by
    rw [hc0Def, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left hLogTwoLeOne hnn
    linarith
  obtain ⟨hQuadraticLeC, hDnLeC, qc, hCoeffAux, hCoeffBound⟩ := successive_minima_constant_bounds n R d
  set boundConst : ℝ := (formParameterBound n R d : ℝ) with hConstantDef
  have hQuadraticLeCReal : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ boundConst := by rw [hConstantDef]; exact_mod_cast hQuadraticLeC
  have hDnLeCReal : ((d : ℝ) * n) ≤ boundConst := by rw [hConstantDef]; exact_mod_cast hDnLeC
  have rc : (n : ℝ) ≤ boundConst := by rw [hConstantDef]; exact_mod_cast qc
  have hWeightedSqLeC : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ boundConst := by
    rw [hConstantDef]; exact_mod_cast hCoeffAux
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ boundConst := by rw [hConstantDef]; exact_mod_cast hCoeffBound
  have hConstNonneg : 0 ≤ boundConst := Nat.cast_nonneg _
  have hCs : boundConst * (1 + h₁ + logAbsDiscr) = boundConst + boundConst * h₁ + boundConst * logAbsDiscr := by ring
  have hConstMulLogNonneg : 0 ≤ boundConst * logAbsDiscr := mul_nonneg hConstNonneg hLogAbsDiscrNonneg
  rw [hV]
  unfold discriminantHeight
  rw [← hLocalAux2, abs_le]
  constructor
  ·
    set placeExponent : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with hMulVec2
    have hLogBound31 : -(d * Real.log P + (weightedSum - Real.log NT)) ≤
        placeExponent * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have hWeightedLogFLe : placeExponent * (Real.log F + n * h₁) + d * Real.log F ≤
        (placeExponent * n ^ 2 + d * n ^ 2) + (placeExponent * n) * h₁ := by
      have e1 : placeExponent * Real.log F ≤ placeExponent * n ^ 2 := mul_le_mul_of_nonneg_left hLogFLeSq (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left hLogFLeSq hdn
      have hExpand8 : placeExponent * (Real.log F + n * h₁) = placeExponent * Real.log F + (placeExponent * n) * h₁ := by ring
      linarith
    have hWeightedSumLe : (placeExponent * n ^ 2 + d * n ^ 2) + (placeExponent * n) * h₁ ≤ boundConst + boundConst * h₁ := by
      have hMulHeightLe : (placeExponent * n) * h₁ ≤ boundConst * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have hLogBound31 : (d : ℝ) * Real.log P + (weightedSum - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log dnFactorial + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (logAbsDiscr / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left hLogConstLeThreeN (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have hExpand8 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have hMulHeightLe : ((d : ℝ) * n) * h₁ ≤ boundConst * h₁ := mul_le_mul_of_nonneg_right hDnLeCReal hh
    have hHalfLogDiscrLe : (n : ℝ) * (logAbsDiscr / 2) ≤ boundConst * logAbsDiscr := by
      have : (n : ℝ) * logAbsDiscr ≤ boundConst * logAbsDiscr := mul_le_mul_of_nonneg_right rc hLogAbsDiscrNonneg
      have : (0 : ℝ) ≤ n * logAbsDiscr := mul_nonneg hnn hLogAbsDiscrNonneg
      linarith
    linarith

end ArithmeticCore.Roth2.Subspace2
