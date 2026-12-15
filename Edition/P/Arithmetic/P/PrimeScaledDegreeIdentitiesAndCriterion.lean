/- Reading edition
Proves natural-number degree identities involving prime-scaled weights and uses weighted
multiplication together with resultant homogeneity to establish an auxiliary criterion for
Witt nonvanishing.
-/

import P.Arithmetic.W.WeightedHomogenizationAndDerivatives

noncomputable section
namespace ArithmeticCore.D
open Polynomial

theorem weighted_disc_deg_add_eq {a N : ℕ} (hN : 1 ≤ N) : a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

theorem prime_scaled_deg_sum_eq {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤ wittDen p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (wittDen p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + wittDen p a N := by
  zify [hN, hD]
  simp only [wittDen]
  push_cast
  ring

theorem prime_scaled_deg_sub_two_prime_eq {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N) (hD : (a + 1) * p ≤ wittDen p a N)
    (h2 : 2 * p ≤ p * (a * N * (N - 1)) + wittDen p a N) :
    p * (a * (N - 1) * (N - 1)) + (wittDen p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + wittDen p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [wittDen]
  push_cast
  ring

theorem aux_witt_criterion_of_res_hom (h0 : WeightedMulStatement)
    (hres : ∀ {F : Type} [Field F] {a N w : ℕ} {G H : (BinaryPolynomial F)[X]}, WeightedMonicForm a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (normInAdjoinRoot G H).IsHomogeneous (N * w)) : CurveRepresentationEstimate := by
  intro p _ K _ _ _ a N latticeInputIndex C0 b hL _ hA q qs qt R R' hComparison hS hq hqs hqt
  obtain ⟨α, β, lam, hSlTwoData⟩ := hL.data
  have hForm := hSlTwoData.form
  have hHom := hL.hom
  have hw1 := hL.hWLowerBound
  obtain ⟨hParamBounds, hN2, hmonic, hWeight, hwG, -, -, hWeightAux, hwb, hDivDelta, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, hHeightAdd, hmono, hdt, hDerivative, hDivEq, hCApply, -⟩ := h0 K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have hOneLeAN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hALeAN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hDenLower : (a + 1) * p ≤ wittDen p a N := by
    simp only [wittDen]
    nlinarith
  have hTwoPLeDen : 2 * p ≤ wittDen p a N := by
    simp only [wittDen]
    nlinarith
  have hANLeANMulPred : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hAux := prime_scaled_deg_sum_eq hN1 hDenLower
  have hMulLeAux : 2 * p ≤ p * (a * N * (N - 1)) + wittDen p a N := by omega
  have hSplit := prime_scaled_deg_sub_two_prime_eq hN1 hOneLeAN hDenLower hMulLeAux
  have hPartition := weighted_disc_deg_add_eq (a := a) hN1
  simp only [homogenizedWittRelation]
  unfold Condition at hS
  generalize hMapEq57 : latticeInputIndex.map (MvPolynomial.map (wittConstCoeff (p := p) (K := K))) = mappedPoly4 at *
  generalize hG : dehomogenizePermuted mappedPoly4 = G at *
  generalize hc : specializeCorrection C0 = c at *
  generalize hΔ : dehomogenize2 (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4)) = Δ at *
  generalize hD : wittDen p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize hDegEq15 : a * (N - 1) * (N - 1) = hIdentity5 at *
  generalize hk : k1_2 p N = k at *
  have hANLeSubTwoP : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans hANLeANMulPred (Nat.le_mul_of_pos_left δ hp1)
    omega
  have hCastEq : ∀ {n m : ℤ} {u : K[X][X]}, n = m → LaurentPoly a n u → LaurentPoly a m u := fun h hu => h ▸ hu
  have hMono : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → LaurentPoly a n u → LaurentPoly a m u := fun h hu => hmono _ _ _ h hu
  have hMul : ∀ {n m : ℕ} {u v : K[X][X]}, LaurentPoly a n u → LaurentPoly a m v → LaurentPoly a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hWitness => hCastEq (by push_cast; ring) (hmul _ _ _ _ hu hWitness)
  have hSub : ∀ {n : ℕ} {u v : K[X][X]}, LaurentPoly a n u → LaurentPoly a n v → LaurentPoly a n (u - v) :=
    fun hu hWitness => (hHeightAdd _ _ _ hu hWitness).2
  have hOne : LaurentPoly a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have hPow : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), LaurentPoly a n u → LaurentPoly a ((m * n : ℕ) : ℤ) (u ^ m) := by
    intro n u m hu
    induction m with
    | zero => simpa using hOne
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact hMul ih hu
  have hQsWeight : LaurentPoly a ((D - (a + 1) * p : ℕ) : ℤ) qs := hCastEq (by push_cast [Nat.cast_sub hDenLower]; ring) hqs
  have hQtWeight : LaurentPoly a ((D - 2 * p : ℕ) : ℤ) qt := hCastEq (by push_cast [Nat.cast_sub hTwoPLeDen]; ring) hqt
  have hBWeight : LaurentPoly a (hIdentity5 : ℕ) b := hCastEq (by rw [← hDegEq15]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hCWeight : LaurentPoly a ((p * (a * N) : ℕ) : ℤ) c := hCastEq (by push_cast; ring) hwc
  have hGWeight : LaurentPoly a ((a * N : ℕ) : ℤ) G := hCastEq (by push_cast; ring) hwG
  have hDerivWeight : LaurentPoly a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    hCastEq (by push_cast [Nat.cast_sub hALeAN]; ring) (hDerivative _ _ hGWeight)
  have hAuxWeight : LaurentPoly a ((a * N - 1 : ℕ) : ℤ) (coeffwiseDerivative2 G) :=
    hCastEq (by push_cast [Nat.cast_sub hOneLeAN]; ring) (hdt _ _ hGWeight)
  have hDeltaNeZero : Δ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hWeightAux
    omega
  have hConstWeight : LaurentPoly a (δ : ℕ) (C Δ) := by
    have h' := (hCApply ((0 : ℕ) : ℤ) Δ 1 hDeltaNeZero).2 hOne
    rw [mul_one, hWeightAux] at h'
    exact hCastEq (by simp) h'
  have hKNonneg : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have hD0 : (0 : ℤ) ≤ D := Nat.cast_nonneg D
  have hRWeight : LaurentPoly a ((p * δ + D : ℕ) : ℤ) R := by
    refine hMono ?_ hS.1
    push_cast
    linarith
  have hRPrimeWeight : LaurentPoly a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine hMono ?_ hS.2
    push_cast [Nat.cast_sub hMulLeAux]
    linarith
  obtain ⟨hb1, hQuotEq⟩ := hDivDelta
  have hQuotWeight : LaurentPoly a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : LaurentPoly a (δ : ℕ) (C Δ - b * derivative G) := hSub hConstWeight (hCastEq (by rw [hPartition]) (hMul hBWeight hDerivWeight))
    have h' := (hDivEq N _ G _ hmonic hWeight hwG hnum).2
    rw [hQuotEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hCastEq (by push_cast [Nat.cast_sub hANLeANMulPred]; ring) h'
  obtain ⟨h1, hFirstQuotEq⟩ := hComparison.1
  have hFirstQuotWeight : LaurentPoly a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : LaurentPoly a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact hMul (hPow p hConstWeight) hq
    have t2 : LaurentPoly a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      hMono (by rw [← hAux]; push_cast; linarith) (hMul (hMul (hPow p hBWeight) hCWeight) hQsWeight)
    have h' := (hDivEq N _ G _ hmonic hWeight hwG (hSub (hSub t1 t2) hRWeight)).2
    rw [hFirstQuotEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hCastEq (by push_cast [Nat.cast_sub (le_trans hANLeSubTwoP (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hSecondQuotEq⟩ := hComparison.2
  have hSecondQuotWeight : LaurentPoly a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : LaurentPoly a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * qt) := by
      rw [C_pow]
      exact hCastEq (by congr 1; omega) (hMul (hPow p hConstWeight) hQtWeight)
    have t2 : LaurentPoly a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * coeffwiseDerivative2 G ^ p * qs) :=
      hCastEq (by rw [← hSplit]; push_cast; ring) (hMul (hMul (hPow p hBWeight) (hPow p hAuxWeight)) hQsWeight)
    have h' := (hDivEq N _ G _ hmonic hWeight hwG (hSub (hSub t1 t2) hRPrimeWeight)).2
    rw [hSecondQuotEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hCastEq (by push_cast [Nat.cast_sub hANLeSubTwoP]; ring) h'
  have hp0 : 0 < p := hp1
  have hCF : IsWeightedBounded a (a * N) mappedPoly4 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hForm.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hForm.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hForm.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hCFFirst := hCF.derivative2
  have hProp5 := hCF.coordWeight
  have hCompanionHomogeneous : (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4)).IsHomogeneous δ := by
    have h' := hres hForm hCFFirst.1 hCFFirst.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [hALeAN, hN1]; ring] at h'
  have hCF2 := is_weighted_homogeneous_of_bound hCF
  have hCoeffOne : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1 =
      ∑ j, renameToZerothCoordinates K (MvPolynomial.pderiv j (embedCurveThreeVars mappedPoly4) ^ p) * MvPolynomial.X (j, 1) + renameToZerothCoordinates K C0 := by
    rw [hw1, map_derivative_eq, hMapEq57]
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4)) =
        ξ (0, 0) ^ (a * N) * evalBivariate8 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates K (MvPolynomial.pderiv 1 (embedCurveThreeVars mappedPoly4))) =
        ξ (0, 0) ^ (a * N - a) * evalBivariate8 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates K (MvPolynomial.pderiv 2 (embedCurveThreeVars mappedPoly4))) =
        ξ (0, 0) ^ (a * N - 1) * evalBivariate8 (coeffwiseDerivative2 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates K C0) =
        ξ (0, 0) ^ (p * (a * N)) * evalBivariate8 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_lifted_ternary_form hCF ξ hx, hG]
    · rw [pderiv_one_homogeneous_lift, eval_lifted_ternary_form hCFFirst ξ hx, dehomogenize_derivative2, hG]
    · rw [pderiv_two_lift, eval_lifted_ternary_form hProp5 ξ hx, dehomogenize_derivative, hG]
    · rw [eval_lifted_weighted_form hHom ξ hx, hc]
    · rw [eval_lifted_binary_form hCompanionHomogeneous ξ hx, hΔ]
  have hResultantDiff : renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) -
      homogenizeBivariate a hIdentity5 b * renameToZerothCoordinates K (MvPolynomial.pderiv 1 (embedCurveThreeVars mappedPoly4)) = renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) * homogenizeBivariate a (δ - a * N) hb1 := by
    apply eq_of_eval_eq_on_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, hEvalFirst, -, -, hEval43⟩ := ev ξ hx
    have hEvalEq56 := congrArg (fun u => evalBivariate8 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hQuotEq
    simp only [eval_bivariate_sub, eval_bivariate_mul, eval_bivariate_C] at hEvalEq56
    rw [map_sub, map_mul, map_mul, hEval43, hEvalFirst, e0, eval_homogenized_polynomial hBWeight ξ hx, eval_homogenized_polynomial hQuotWeight ξ hx]
    have k1_2 : ξ (0, 0) ^ hIdentity5 * ξ (0, 0) ^ (a * N - a) = ξ (0, 0) ^ δ := by rw [← pow_add, hPartition]
    have k2 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (δ - a * N) = ξ (0, 0) ^ δ := by
      rw [← pow_add, Nat.add_sub_cancel' hANLeANMulPred]
    linear_combination ξ (0, 0) ^ δ * hEvalEq56 -
      (evalBivariate8 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1_2 -
      (evalBivariate8 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 hb1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2
  have hB1 : renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) ^ p * homogenizeBivariate a D q -
      MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * homogenizeBivariate a hIdentity5 b ^ p * homogenizeBivariate a (D - (a + 1) * p) qs * renameToZerothCoordinates K C0 -
      homogenizeBivariate a (p * δ + D) R = renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) * homogenizeBivariate a (p * δ + D - a * N) h1 := by
    apply eq_of_eval_eq_on_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, -, hEvalThird, hEval43⟩ := ev ξ hx
    have hEvalEq56 := congrArg (fun u => evalBivariate8 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hFirstQuotEq
    simp only [eval_bivariate_sub, eval_bivariate_mul, eval_bivariate_pow, eval_bivariate_C, Polynomial.eval_pow] at hEvalEq56
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [hEval43, e0, hEvalThird, eval_homogenized_polynomial hq ξ hx, eval_homogenized_polynomial hBWeight ξ hx, eval_homogenized_polynomial hQsWeight ξ hx, eval_homogenized_polynomial hRWeight ξ hx,
      eval_homogenized_polynomial hFirstQuotWeight ξ hx]
    have k1_2 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ D = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_mul, ← pow_add, mul_comm δ p]
    have k2 : ξ (0, 0) ^ p * (ξ (0, 0) ^ hIdentity5) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * ξ (0, 0) ^ (p * (a * N)) =
        ξ (0, 0) ^ (p * δ + D) := by
      rw [← hAux]
      ring
    have hLower8 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - a * N) = ξ (0, 0) ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D) * hEvalEq56 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * evalBivariate8 q (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1_2 -
      (evalBivariate8 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        evalBivariate8 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k2 -
      (evalBivariate8 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 h1 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * hLower8
  have hCombination : renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) ^ p * homogenizeBivariate a (D - 2 * p) qt -
      homogenizeBivariate a hIdentity5 b ^ p * homogenizeBivariate a (D - (a + 1) * p) qs * renameToZerothCoordinates K (MvPolynomial.pderiv 2 (embedCurveThreeVars mappedPoly4)) ^ p -
      homogenizeBivariate a (p * δ + D - 2 * p) R' = renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) * homogenizeBivariate a (p * δ + D - 2 * p - a * N) h2 := by
    apply eq_of_eval_eq_on_ne_zero ((0 : Fin 3), (0 : Fin 2))
    intro ξ hx
    obtain ⟨e0, -, hEvalSecond, -, hEval43⟩ := ev ξ hx
    have hEvalEq56 := congrArg (fun u => evalBivariate8 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hSecondQuotEq
    simp only [eval_bivariate_sub, eval_bivariate_mul, eval_bivariate_pow, eval_bivariate_C, Polynomial.eval_pow] at hEvalEq56
    simp only [map_sub, map_mul, map_pow]
    rw [hEval43, e0, hEvalSecond, eval_homogenized_polynomial hQtWeight ξ hx, eval_homogenized_polynomial hBWeight ξ hx, eval_homogenized_polynomial hQsWeight ξ hx, eval_homogenized_polynomial hRPrimeWeight ξ hx,
      eval_homogenized_polynomial hSecondQuotWeight ξ hx]
    have k1_2 : (ξ (0, 0) ^ δ) ^ p * ξ (0, 0) ^ (D - 2 * p) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have k2 : (ξ (0, 0) ^ hIdentity5) ^ p * ξ (0, 0) ^ (D - (a + 1) * p) * (ξ (0, 0) ^ (a * N - 1)) ^ p =
        ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← hSplit]
      ring
    have hLower8 : ξ (0, 0) ^ (a * N) * ξ (0, 0) ^ (p * δ + D - 2 * p - a * N) = ξ (0, 0) ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination ξ (0, 0) ^ (p * δ + D - 2 * p) * hEvalEq56 +
      ((Δ.eval (ξ (2, 0) / ξ (0, 0))) ^ p * evalBivariate8 qt (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * k1_2 -
      (evalBivariate8 b (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p *
        evalBivariate8 qs (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 (coeffwiseDerivative2 G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ^ p) * k2 -
      (evalBivariate8 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) *
        evalBivariate8 h2 (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) * hLower8
  have hPowEq : renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) ^ p = homogenizeBivariate a hIdentity5 b ^ p * renameToZerothCoordinates K (MvPolynomial.pderiv 1 (embedCurveThreeVars mappedPoly4)) ^ p + renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) ^ p * homogenizeBivariate a (δ - a * N) hb1 ^ p := by
    rw [show renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) = homogenizeBivariate a hIdentity5 b * renameToZerothCoordinates K (MvPolynomial.pderiv 1 (embedCurveThreeVars mappedPoly4)) + renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) * homogenizeBivariate a (δ - a * N) hb1 by linear_combination hResultantDiff, add_pow_char, mul_pow, mul_pow]
  have hCoeffDiff : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1 - renameToZerothCoordinates K (MvPolynomial.pderiv 1 (embedCurveThreeVars mappedPoly4)) ^ p * liftRelationMiddle p a - renameToZerothCoordinates K (MvPolynomial.pderiv 2 (embedCurveThreeVars mappedPoly4)) ^ p * HeightSizeComparisons p - MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * renameToZerothCoordinates K C0 =
      ((a * N : ℕ) : hInitialBound3 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) ^ p := by
    rw [hCoeffOne]
    exact weighted_homogeneous_frobenius_identity C0 hCF2
  have key : renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly4 (derivative mappedPoly4))) ^ p * (homogenizeBivariate a D q + homogenizeBivariate a (D - (a + 1) * p) qs * liftRelationMiddle p a + homogenizeBivariate a (D - 2 * p) qt * HeightSizeComparisons p) =
      homogenizeBivariate a (p * δ + D) R + homogenizeBivariate a (p * δ + D - 2 * p) R' * HeightSizeComparisons p + renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) * (homogenizeBivariate a (p * δ + D - a * N) h1 + homogenizeBivariate a (p * δ + D - 2 * p - a * N) h2 * HeightSizeComparisons p) +
      renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) ^ p * (homogenizeBivariate a (δ - a * N) hb1 ^ p * homogenizeBivariate a (D - (a + 1) * p) qs * liftRelationMiddle p a - ((a * N : ℕ) : hInitialBound3 K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * homogenizeBivariate a hIdentity5 b ^ p * homogenizeBivariate a (D - (a + 1) * p) qs) +
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1 * (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ p * homogenizeBivariate a hIdentity5 b ^ p * homogenizeBivariate a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + HeightSizeComparisons p * hCombination + (homogenizeBivariate a (D - (a + 1) * p) qs * liftRelationMiddle p a) * hPowEq - (homogenizeBivariate a hIdentity5 b ^ p * homogenizeBivariate a (D - (a + 1) * p) qs) * hCoeffDiff
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : hInitialBound3 K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (hWidth a p) m →
        φ.IsWeightedHomogeneous (hWidth a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : hInitialBound3 K) ^ n).IsWeightedHomogeneous (hWidth a p) (n * hWidth a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (hWidth a p) v).pow n
    have hCastC : (MvPolynomial.C (a : K) : hInitialBound3 K) = (a : hInitialBound3 K) := map_natCast _ _
    have hS1 : (liftRelationMiddle p a : hInitialBound3 K).IsWeightedHomogeneous (hWidth a p) (p + p * a) := by
      rw [liftRelationMiddle, ← hCastC, ← pow_one (MvPolynomial.X ((1 : Fin 3), (1 : Fin 2)) : hInitialBound3 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : hInitialBound3 K)]
      exact (wt (by simp [hWidth, hMul7]) ((hX (0, 0) p).mul (hX (1, 1) 1))).sub
        (wt (by simp [hWidth, hMul7] <;> ring) (((MvPolynomial.isWeightedHomogeneous_C (hWidth a p) (a : K)).mul
          (hX (1, 0) p)).mul (hX (0, 1) 1)))
    have hWeightedHomog : (HeightSizeComparisons p : hInitialBound3 K).IsWeightedHomogeneous (hWidth a p) (2 * p) := by
      rw [HeightSizeComparisons, ← pow_one (MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) : hInitialBound3 K),
        ← pow_one (MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) : hInitialBound3 K)]
      exact (wt (by simp [hWidth, hMul7] <;> ring) ((hX (0, 0) p).mul (hX (2, 1) 1))).sub
        (wt (by simp [hWidth, hMul7] <;> ring) ((hX (2, 0) p).mul (hX (0, 1) 1)))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((lift_is_weighted_homogeneous p hQsWeight).mul hS1)
    have hWeightAtD := wt (n := D) (by omega) ((lift_is_weighted_homogeneous p hQtWeight).mul hWeightedHomog)
    exact ((lift_is_weighted_homogeneous p hq).add e2).add hWeightAtD
  ·
    obtain ⟨A1, hA1⟩ := exists_shifted_bound hS.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := exists_shifted_bound hS.2 (D + k) (e := p * δ + D - 2 * p) (by push_cast [Nat.cast_sub hMulLeAux]; linarith)
    rw [key, hA1, hA2]
    have m0 : MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1} := Ideal.subset_span (Set.mem_insert _ _)
    have hMemSpan : renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4) ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hCoeffMemSpan : (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1 ∈ Ideal.span {MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ (D + k), renameToZerothCoordinates K (embedCurveThreeVars mappedPoly4), (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars latticeInputIndex)).coeff 1} :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hMemSpan))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hMemSpan p hp0))) (Ideal.mul_mem_right _ _ hCoeffMemSpan)
  ·
    intro ξ hXiCond hXiAux hx _ hRadius hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hXiCond, hXiAux, mul_zero, zero_mul, add_zero,
      zero_pow hp0.ne'] at hk'
    rw [eval_homogenized_polynomial hRWeight ξ hx, eval_homogenized_polynomial hRPrimeWeight ξ hx] at hk'
    apply hRadius
    have hPowNeZero : ξ (0, 0) ^ (p * δ + D - 2 * p) ≠ 0 := pow_ne_zero _ hx
    have hX2 : ξ (0, 0) ^ (2 * p) ≠ 0 := pow_ne_zero _ hx
    have hPowSplit : ξ (0, 0) ^ (p * δ + D) = ξ (0, 0) ^ (p * δ + D - 2 * p) * ξ (0, 0) ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hPowSplit] at hk'
    have h5 : ξ (0, 0) ^ (p * δ + D - 2 * p) * (ξ (0, 0) ^ (2 * p) * evalBivariate8 R (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) +
        evalBivariate8 R' (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) * MvPolynomial.eval ξ (HeightSizeComparisons p)) = 0 := by
      linear_combination -hk'
    have hFactorZero := (mul_eq_zero.mp h5).resolve_left hPowNeZero
    field_simp
    linear_combination hFactorZero

end ArithmeticCore.D
