/- Reading edition
Combines weighted degree identities with the curve and tower approximation hypotheses to
establish the stated nonvanishing implication for an auxiliary polynomial.
-/

import P.ExplicitBounds.W.WeightedChartEvaluationAndDerivatives
import P.ExplicitBounds.W.WeightedHomogeneityOfCompanionNorms
import P.ExplicitBounds.B.BivariateWeightedDegreeArithmetic

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem norm_multiplier_weight_add_derivative {a N : ℕ} (hN : 1 ≤ N) :
    a * (N - 1) * (N - 1) + (a * N - a) = a * N * (N - 1) := by
  have haN : a ≤ a * N := Nat.le_mul_of_pos_right a hN
  zify [hN, haN]
  ring

private theorem tower_weight_sum_eq {p a N : ℕ} (hN : 1 ≤ N) (hD : (a + 1) * p ≤
    homogenizationWeight p a N) :
    p + p * (a * (N - 1) * (N - 1)) + (homogenizationWeight p a N - (a + 1) * p) + p * (a * N) =
      p * (a * N * (N - 1)) + homogenizationWeight p a N := by
  zify [hN, hD]
  simp only [homogenizationWeight]
  push_cast
  ring

private theorem tower_weight_sum_eq_sub_two_p {p a N : ℕ} (hN : 1 ≤ N) (haN : 1 ≤ a * N)
    (hD : (a + 1) * p ≤ homogenizationWeight p a N) (h2 : 2 * p ≤ p * (a * N * (N - 1)) +
        homogenizationWeight p a N) :
    p * (a * (N - 1) * (N - 1)) + (homogenizationWeight p a N - (a + 1) * p) + p * (a * N - 1) =
      p * (a * N * (N - 1)) + homogenizationWeight p a N - 2 * p := by
  zify [hN, haN, hD, h2]
  simp only [homogenizationWeight]
  push_cast
  ring

theorem tower_auxiliary_nonvanishing : Curves2.TowerNonvanishingStatement := by
  intro p _ K _ _ _ a N latticeInputIndex C0 b hL _ hA q qs qt R R' hComparison hS hq hqs hqt
  obtain ⟨α, β, lam, hLift⟩ := hL.exists_decomp
  have hLiftProperty := hLift.polyData
  obtain ⟨hParamBounds, hN2, hmonic, hWeight, hwG, -, -, hWeightAux, hwb, hDivDelta, hwc, -, -, -⟩ := hA
  obtain ⟨hmul, hCurveAux, hmono, hdt, hDerivationMatrix, hProductMembership, hCApply, -⟩ := Curves2.weighted_degree_calculus K a
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hN1 : 1 ≤ N := by omega
  have hOneLeAN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hALeAN : a ≤ a * N := Nat.le_mul_of_pos_right a (by omega)
  have hSuccAMulPLeD : (a + 1) * p ≤ homogenizationWeight p a N :=
      by simp only [homogenizationWeight]; nlinarith
  have hTwoPLeD : 2 * p ≤ homogenizationWeight p a N := by simp only [homogenizationWeight]; nlinarith
  have hANLeANMulPred : a * N ≤ a * N * (N - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hAuxLowerBound := tower_weight_sum_eq hN1 hSuccAMulPLeD
  have hTwoPLeSum : 2 * p ≤ p * (a * N * (N - 1)) + homogenizationWeight p a N := by omega
  have hComparisonBound := tower_weight_sum_eq_sub_two_p hN1 hOneLeAN hSuccAMulPLeD hTwoPLeSum
  have hPredIdentity := norm_multiplier_weight_add_derivative (a := a) hN1
  simp only [homogenizedApproximation]
  unfold HasRemainderWeightBounds at hS
  generalize hMapEq33 : latticeInputIndex.map (MvPolynomial.map (wittReduction (p := p) (K := K))) = mappedPoly3 at *
  generalize hG : Curves2.dehomogenize mappedPoly3 = G at *
  generalize hc : dehomogenizeTernaryForm C0 = c at *
  generalize hΔ : dehomogenizeBinaryForm (normInAdjoinRoot mappedPoly3 (derivative mappedPoly3)) = Δ at *
  generalize hD : homogenizationWeight p a N = D at *
  generalize hδ : a * N * (N - 1) = δ at *
  generalize hdegDef : a * (N - 1) * (N - 1) = degProd at *
  generalize hk : ceilDivFourN p N = k at *
  have hANLeSubTwoP : a * N ≤ p * δ + D - 2 * p := by
    have : a * N ≤ p * δ := le_trans hANLeANMulPred (Nat.le_mul_of_pos_left δ hp1)
    omega
  have hWeightCongr : ∀ {n m : ℤ} {u : K[X][X]}, n = m → HasWeightedDegreeBound a n u → HasWeightedDegreeBound a m u :=
      fun h hu => h ▸ hu
  have hWeightMono : ∀ {n m : ℤ} {u : K[X][X]}, n ≤ m → HasWeightedDegreeBound a n u → HasWeightedDegreeBound a m u :=
    fun h hu => hmono _ _ _ h hu
  have hWeightMul : ∀ {n m : ℕ} {u v : K[X][X]}, HasWeightedDegreeBound a n u → HasWeightedDegreeBound a m v →
      HasWeightedDegreeBound a ((n + m : ℕ) : ℤ) (u * v) :=
    fun hu hWitness => hWeightCongr (by push_cast; ring) (hmul _ _ _ _ hu hWitness)
  have hWeightSub : ∀ {n : ℕ} {u v : K[X][X]}, HasWeightedDegreeBound a n u → HasWeightedDegreeBound a n v →
      HasWeightedDegreeBound a n (u - v) :=
    fun hu hWitness => (hCurveAux _ _ _ hu hWitness).2
  have hWeightOne : HasWeightedDegreeBound a ((0 : ℕ) : ℤ) (1 : K[X][X]) := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h] at hi
  have hWeightPow : ∀ {n : ℕ} {u : K[X][X]} (m : ℕ), HasWeightedDegreeBound a n u → HasWeightedDegreeBound a ((m * n : ℕ) : ℤ) (u ^
      m) := by
    intro n u m hu
    induction m with
    | zero => simpa using hWeightOne
    | succ m ih => rw [pow_succ, Nat.succ_mul]; exact hWeightMul ih hu
  have hWeightQs : HasWeightedDegreeBound a ((D - (a + 1) * p : ℕ) : ℤ) qs :=
    hWeightCongr (by push_cast [Nat.cast_sub hSuccAMulPLeD]; ring) hqs
  have hWeightQt : HasWeightedDegreeBound a ((D - 2 * p : ℕ) : ℤ) qt := hWeightCongr
      (by push_cast [Nat.cast_sub hTwoPLeD]; ring) hqt
  have hWeightB : HasWeightedDegreeBound a (degProd : ℕ) b := hWeightCongr (by rw [← hdegDef]; push_cast [Nat.cast_sub hN1]; ring) hwb
  have hWeightC : HasWeightedDegreeBound a ((p * (a * N) : ℕ) : ℤ) c := hWeightCongr (by push_cast; ring) hwc
  have hWeightG : HasWeightedDegreeBound a ((a * N : ℕ) : ℤ) G := hWeightCongr (by push_cast; ring) hwG
  have hWeightDerivativeG : HasWeightedDegreeBound a ((a * N - a : ℕ) : ℤ) (derivative G) :=
    hWeightCongr (by push_cast [Nat.cast_sub hALeAN]; ring) (hDerivationMatrix _ _ hWeightG)
  have hWeightPartialG : HasWeightedDegreeBound a ((a * N - 1 : ℕ) : ℤ) (innerDerivative G) :=
    hWeightCongr (by push_cast [Nat.cast_sub hOneLeAN]; ring) (hdt _ _ hWeightG)
  have hDeltaNeZero : Δ ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hWeightAux
    omega
  have hWeightConstDelta : HasWeightedDegreeBound a (δ : ℕ) (C Δ) := by
    have h' := (hCApply ((0 : ℕ) : ℤ) Δ 1 hDeltaNeZero).2 hWeightOne
    rw [mul_one, hWeightAux] at h'
    exact hWeightCongr (by simp) h'
  have hWeightR : HasWeightedDegreeBound a ((p * δ + D : ℕ) : ℤ) R := by
    refine hWeightMono ?_ hS.1
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have hWeightRPrime : HasWeightedDegreeBound a ((p * δ + D - 2 * p : ℕ) : ℤ) R' := by
    refine hWeightMono ?_ hS.2
    push_cast [Nat.cast_sub hTwoPLeSum]
    linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  obtain ⟨hb1, hDeltaFactorEq⟩ := hDivDelta
  have hWeightDeltaQuotient : HasWeightedDegreeBound a ((δ - a * N : ℕ) : ℤ) hb1 := by
    have hnum : HasWeightedDegreeBound a (δ : ℕ) (C Δ - b * derivative G) :=
      hWeightSub hWeightConstDelta (hWeightCongr (by rw [hPredIdentity]) (hWeightMul hWeightB hWeightDerivativeG))
    have h' := (hProductMembership N _ G _ hmonic hWeight hwG hnum).2
    rw [hDeltaFactorEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hWeightCongr (by push_cast [Nat.cast_sub hANLeANMulPred]; ring) h'
  obtain ⟨h1, hFirstComparisonEq⟩ := hComparison.1
  have hWeightFirstQuotient : HasWeightedDegreeBound a ((p * δ + D - a * N : ℕ) : ℤ) h1 := by
    have t1 : HasWeightedDegreeBound a ((p * δ + D : ℕ) : ℤ) (C (Δ ^ p) * q) := by
      rw [C_pow]
      exact hWeightMul (hWeightPow p hWeightConstDelta) hq
    have t2 : HasWeightedDegreeBound a ((p * δ + D : ℕ) : ℤ) (b ^ p * c * qs) :=
      hWeightMono (by rw [← hAuxLowerBound]; push_cast; linarith) (hWeightMul (hWeightMul (hWeightPow p hWeightB) hWeightC) hWeightQs)
    have h' := (hProductMembership N _ G _ hmonic hWeight hwG (hWeightSub (hWeightSub t1 t2) hWeightR)).2
    rw [hFirstComparisonEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hWeightCongr (by push_cast [Nat.cast_sub (le_trans hANLeSubTwoP (Nat.sub_le _ _))]; ring) h'
  obtain ⟨h2, hSecondComparisonEq⟩ := hComparison.2
  have hWeightSecondQuotient : HasWeightedDegreeBound a ((p * δ + D - 2 * p - a * N : ℕ) : ℤ) h2 := by
    have t1 : HasWeightedDegreeBound a ((p * δ + D - 2 * p : ℕ) : ℤ) (C (Δ ^ p) * qt) := by
      rw [C_pow]
      exact hWeightCongr (by congr 1; omega) (hWeightMul (hWeightPow p hWeightConstDelta) hWeightQt)
    have t2 : HasWeightedDegreeBound a ((p * δ + D - 2 * p : ℕ) : ℤ) (b ^ p * innerDerivative G ^ p * qs) :=
      hWeightCongr (by rw [← hComparisonBound]; push_cast; ring) (hWeightMul (hWeightMul (hWeightPow p hWeightB)
          (hWeightPow p hWeightPartialG)) hWeightQs)
    have h' := (hProductMembership N _ G _ hmonic hWeight hwG (hWeightSub (hWeightSub t1 t2) hWeightRPrime)).2
    rw [hSecondComparisonEq, Polynomial.mul_divByMonic_cancel_left _ hmonic] at h'
    exact hWeightCongr (by push_cast [Nat.cast_sub hANLeSubTwoP]; ring) h'
  have hCF : IsWeightedGraded a (a * N) mappedPoly3 := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hLiftProperty.deg]; exact h)]
        exact MvPolynomial.isHomogeneous_zero _ _ _
      · rw [← Nat.mul_sub]
        exact hLiftProperty.hom i h
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hLiftProperty.deg]; exact Nat.lt_of_mul_lt_mul_left hi)
  have hCurveProperty := hCF.derivative2
  have hCompanionHomogeneous : (normInAdjoinRoot mappedPoly3 (derivative mappedPoly3)).IsHomogeneous δ := by
    have h' := upper_companion_is_homogeneous hLiftProperty hCurveProperty.1 hCurveProperty.2
    rwa [show N * (a * N - a) = δ by rw [← hδ]; zify [hALeAN, hN1]; ring] at h'
  have ev : ∀ ξ : Fin 3 × Fin 2 → K, ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K (threeVariableEmbedding mappedPoly3)) =
        ξ (0, 0) ^ (a * N) * evalBivariate2 G (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K (MvPolynomial.pderiv 1 (threeVariableEmbedding mappedPoly3))) =
        ξ (0, 0) ^ (a * N - a) *
          evalBivariate2 (derivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K (MvPolynomial.pderiv 2 (threeVariableEmbedding mappedPoly3))) =
        ξ (0, 0) ^ (a * N - 1) * evalBivariate2 (innerDerivative G) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)
            ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K C0) =
        ξ (0, 0) ^ (p * (a * N)) * evalBivariate2 c (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) ∧
      MvPolynomial.eval ξ (renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2] (normInAdjoinRoot mappedPoly3 (derivative
          mappedPoly3)))) =
        ξ (0, 0) ^ δ * Δ.eval (ξ (2, 0) / ξ (0, 0)) := by
    intro ξ hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eval_lift_weighted_embedding hCF ξ hx, hG]
    · rw [pderiv_one_homogenize, eval_lift_weighted_embedding hCurveProperty ξ hx, dehomogenize_derivative2, hG]
    · rw [pderiv_two_homogenize, eval_lift_weighted_embedding hCF.coordinate_derivative_one ξ hx, dehomogenize_pderiv_one3, hG]
    · rw [eval_lift_weighted_homogeneous hL.isWeightedHomogeneous_of_exactWeight ξ hx, hc]
    · rw [eval_lift_renamed_homogeneous hCompanionHomogeneous ξ hx, hΔ]
  have hLiftIdentity := hL.witt_eval_eq
  rw [map_homogenize, hMapEq33] at hLiftIdentity
  have hCurveIdentity := frobenius_euler_identity C0 (homogenize_isWeightedHomogeneous hCF)
  rw [← hLiftIdentity] at hCurveIdentity
  set wittEval := (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoTermWittVariables p K)
      (threeVariableEmbedding latticeInputIndex)).coeff 1
  set renamedCompanion := renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3),
      2] (normInAdjoinRoot mappedPoly3 (derivative mappedPoly3)))
  set curvePoly := renameToZerothCoordinates2 K (threeVariableEmbedding mappedPoly3)
  set liftedPartialOne := renameToZerothCoordinates2 K (MvPolynomial.pderiv 1 (threeVariableEmbedding mappedPoly3))
  set partialZ := renameToZerothCoordinates2 K (MvPolynomial.pderiv 2 (threeVariableEmbedding mappedPoly3))
  set x0 : CurveWittPolynomial K := MvPolynomial.X ((0 : Fin 3), (0 : Fin 2))
  have hDerivativeFactorEq : renamedCompanion - weightedHomogenization2 a degProd b * liftedPartialOne =
      curvePoly * weightedHomogenization2 a (δ - a * N) hb1 := by
    refine eq_of_eval_eq_off_hyperplane ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, hEvalFirst, -, -, hEvalSpec7⟩ := ev ξ hx
    have hEvalCongr := congrArg (fun u => evalBivariate2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hDeltaFactorEq
    simp only [chart_eval_sub, evalTwo_mul, evalTwo_C] at hEvalCongr
    rw [map_sub, map_mul, map_mul, hEvalSpec7, hEvalFirst, e0, eval_weightedHomogenize hWeightB ξ hx,
        eval_weightedHomogenize hWeightDeltaQuotient ξ hx]
    set x := ξ (0, 0)
    have hPowMul3 : x ^ degProd * x ^ (a * N - a) = x ^ δ := by rw [← pow_add, hPredIdentity]
    have hPowSplit3 : x ^ (a * N) * x ^ (δ - a * N) = x ^ δ := by rw [← pow_add, Nat.add_sub_cancel' hANLeANMulPred]
    linear_combination x ^ δ * hEvalCongr - (evalBivariate2 b _ _ * evalBivariate2 (derivative G) _ _) * hPowMul3 -
      (evalBivariate2 G _ _ * evalBivariate2 hb1 _ _) * hPowSplit3
  have hB1 : renamedCompanion ^ p * weightedHomogenization2 a D q - x0 ^ p * weightedHomogenization2 a degProd b ^ p *
      weightedHomogenization2 a (D - (a
      + 1) * p) qs *
      renameToZerothCoordinates2 K C0 - weightedHomogenization2 a (p * δ + D) R =
          curvePoly * weightedHomogenization2 a (p * δ + D - a * N) h1 :=
          by
    refine eq_of_eval_eq_off_hyperplane ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, -, hEvalThird, hEvalSpec7⟩ := ev ξ hx
    have hEvalCongr := congrArg (fun u => evalBivariate2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hFirstComparisonEq
    simp only [chart_eval_sub, evalTwo_mul, chart_eval_pow, evalTwo_C, Polynomial.eval_pow] at hEvalCongr
    simp only [x0, map_sub, map_mul, map_pow, MvPolynomial.eval_X]
    rw [hEvalSpec7, e0, hEvalThird, eval_weightedHomogenize hq ξ hx, eval_weightedHomogenize hWeightB ξ hx,
        eval_weightedHomogenize hWeightQs ξ hx,
      eval_weightedHomogenize hWeightR ξ hx, eval_weightedHomogenize hWeightFirstQuotient ξ hx]
    set x := ξ (0, 0)
    have hPowMul3 : (x ^ δ) ^ p * x ^ D = x ^ (p * δ + D) := by rw [← pow_mul, ← pow_add, mul_comm δ p]
    have hPowSplit3 : x ^ p * (x ^ degProd) ^ p * x ^ (D - (a + 1) * p) * x ^ (p * (a * N)) =
        x ^ (p * δ + D) := by
      rw [← hAuxLowerBound]
      ring
    have hPowCombine : x ^ (a * N) * x ^ (p * δ + D - a * N) = x ^ (p * δ + D) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D) * hEvalCongr + (Δ.eval _ ^ p * evalBivariate2 q _ _) * hPowMul3 -
      (evalBivariate2 b _ _ ^ p * evalBivariate2 qs _ _ * evalBivariate2 c _ _) * hPowSplit3 - (evalBivariate2 G _ _ *
          evalBivariate2 h1 _ _) *
          hPowCombine
  have hPowComparison : renamedCompanion ^ p * weightedHomogenization2 a (D - 2 * p) qt -
      weightedHomogenization2 a degProd b ^ p * weightedHomogenization2 a (D -
      (a + 1) * p) qs *
      partialZ ^ p - weightedHomogenization2 a (p * δ + D - 2 * p) R' = curvePoly * weightedHomogenization2 a (p * δ + D - 2 * p - a *
          N) h2 := by
    refine eq_of_eval_eq_off_hyperplane ((0 : Fin 3), (0 : Fin 2)) fun ξ hx => ?_
    obtain ⟨e0, -, hEvalSecond, -, hEvalSpec7⟩ := ev ξ hx
    have hEvalCongr := congrArg (fun u => evalBivariate2 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hSecondComparisonEq
    simp only [chart_eval_sub, evalTwo_mul, chart_eval_pow, evalTwo_C, Polynomial.eval_pow] at hEvalCongr
    simp only [map_sub, map_mul, map_pow]
    rw [hEvalSpec7, e0, hEvalSecond, eval_weightedHomogenize hWeightQt ξ hx, eval_weightedHomogenize hWeightB ξ hx,
        eval_weightedHomogenize hWeightQs ξ hx,
      eval_weightedHomogenize hWeightRPrime ξ hx, eval_weightedHomogenize hWeightSecondQuotient ξ hx]
    set x := ξ (0, 0)
    have hPowMul3 : (x ^ δ) ^ p * x ^ (D - 2 * p) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.mul_comm δ p
      omega
    have hPowSplit3 : (x ^ degProd) ^ p * x ^ (D - (a + 1) * p) * (x ^ (a * N - 1)) ^ p =
        x ^ (p * δ + D - 2 * p) := by
      rw [← hComparisonBound]
      ring
    have hPowCombine : x ^ (a * N) * x ^ (p * δ + D - 2 * p - a * N) = x ^ (p * δ + D - 2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    linear_combination x ^ (p * δ + D - 2 * p) * hEvalCongr + (Δ.eval _ ^ p * evalBivariate2 qt _ _) * hPowMul3 -
      (evalBivariate2 b _ _ ^ p * evalBivariate2 qs _ _ * evalBivariate2 (innerDerivative G) _ _ ^ p) *
          hPowSplit3 - (evalBivariate2 G _ _ *
          evalBivariate2 h2 _ _) * hPowCombine
  have hDerivativePowEq : renamedCompanion ^ p = weightedHomogenization2 a degProd b ^ p * liftedPartialOne ^ p +
      curvePoly ^ p * weightedHomogenization2 a (δ - a * N) hb1 ^
      p := by
    rw [show renamedCompanion = weightedHomogenization2 a degProd b * liftedPartialOne + curvePoly *
        weightedHomogenization2 a (δ - a * N) hb1
        by linear_combination hDerivativeFactorEq,
      add_pow_char, mul_pow, mul_pow]
  have key : renamedCompanion ^ p * (weightedHomogenization2 a D q + weightedHomogenization2 a (D - (a + 1) *
      p) qs * weightedWittSMinor p a +
        weightedHomogenization2 a (D - 2 * p) qt * wittTMinor p) =
      weightedHomogenization2 a (p * δ + D) R + weightedHomogenization2 a (p * δ + D - 2 * p) R' * wittTMinor p +
        curvePoly * (weightedHomogenization2 a (p * δ + D - a * N) h1 + weightedHomogenization2 a (p * δ + D - 2 * p - a * N) h2
            * wittTMinor p) +
        curvePoly ^ p * (weightedHomogenization2 a (δ - a * N) hb1 ^ p * weightedHomogenization2 a (D - (a + 1) * p) qs *
            weightedWittSMinor p a -
          ((a * N : ℕ) : CurveWittPolynomial K) * MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) *
            weightedHomogenization2 a degProd b ^ p * weightedHomogenization2 a (D - (a + 1) * p) qs) +
        wittEval * (x0 ^ p * weightedHomogenization2 a degProd b ^ p * weightedHomogenization2 a (D - (a + 1) * p) qs) := by
    linear_combination hB1 + wittTMinor p * hPowComparison + (weightedHomogenization2 a (D - (a + 1) * p) qs * weightedWittSMinor p
        a) * hDerivativePowEq -
      (weightedHomogenization2 a degProd b ^ p * weightedHomogenization2 a (D - (a + 1) * p) qs) * hCurveIdentity
  refine ⟨?_, ?_, ?_⟩
  ·
    have wt : ∀ {φ : CurveWittPolynomial K} {m n : ℕ}, m = n → φ.IsWeightedHomogeneous (curveWittWeights a
        p) m →
        φ.IsWeightedHomogeneous (curveWittWeights a p) n := fun h hφ => h ▸ hφ
    have hX : ∀ (v : Fin 3 × Fin 2) (n : ℕ),
        ((MvPolynomial.X v : CurveWittPolynomial K) ^ n).IsWeightedHomogeneous (curveWittWeights a p) (n *
            curveWittWeights a p v) :=
      fun v n => (MvPolynomial.isWeightedHomogeneous_X K (curveWittWeights a p) v).pow n
    have hX1 : ∀ v : Fin 3 × Fin 2,
        (MvPolynomial.X v : CurveWittPolynomial K).IsWeightedHomogeneous (curveWittWeights a p)
            (curveWittWeights a p v) :=
      MvPolynomial.isWeightedHomogeneous_X K (curveWittWeights a p)
    have hCNatCast : (MvPolynomial.C (a : K) : CurveWittPolynomial K) = (a : CurveWittPolynomial K) := map_natCast _ _
    have hS1 : (weightedWittSMinor p a : CurveWittPolynomial K).IsWeightedHomogeneous (curveWittWeights a p) (p + p *
        a) := by
      rw [weightedWittSMinor, ← hCNatCast]
      exact (wt (by simp [curveWittWeights, curveWeights]) ((hX (0, 0) p).mul (hX1 (1, 1)))).sub
        (wt (by simp [curveWittWeights, curveWeights]; ring)
          (((MvPolynomial.isWeightedHomogeneous_C (curveWittWeights a p) (a : K)).mul
            (hX (1, 0) p)).mul (hX1 (0, 1))))
    have hWeightedHomogeneous : (wittTMinor p : CurveWittPolynomial K).IsWeightedHomogeneous (curveWittWeights a p) (2 * p) :=
        by
      rw [wittTMinor]
      exact (wt
          (by simp [curveWittWeights, curveWeights]; ring) ((hX (0, 0) p).mul (hX1 (2, 1)))).sub
        (wt (by simp [curveWittWeights, curveWeights]; ring) ((hX (2, 0) p).mul (hX1 (0, 1))))
    have hap : (a + 1) * p = p + p * a := by ring
    have e2 := wt (n := D) (by omega) ((weightedHomogenize_isWeightedHomogeneous p hWeightQs).mul hS1)
    have hWeightAtD := wt (n := D) (by omega) ((weightedHomogenize_isWeightedHomogeneous p hWeightQt).mul hWeightedHomogeneous)
    exact ((weightedHomogenize_isWeightedHomogeneous p hq).add e2).add hWeightAtD
  ·
    obtain ⟨A1, hA1⟩ := X_pow_dvd_homogenize hS.1 (D + k) (e := p * δ + D) (by push_cast; linarith)
    obtain ⟨A2, hA2⟩ := X_pow_dvd_homogenize hS.2 (D + k) (e := p * δ + D - 2 * p)
      (by push_cast [Nat.cast_sub hTwoPLeSum]; linarith)
    rw [key, hA1, hA2]
    have m0 : x0 ^ (D + k) ∈ Ideal.span {x0 ^ (D + k), curvePoly, wittEval} := Ideal.subset_span (by simp)
    have hLeftMemSpan : curvePoly ∈ Ideal.span {x0 ^ (D + k), curvePoly, wittEval} := Ideal.subset_span (by simp)
    have hRightMemSpan : wittEval ∈ Ideal.span {x0 ^ (D + k), curvePoly, wittEval} := Ideal.subset_span (by simp)
    exact add_mem (add_mem (add_mem (add_mem (Ideal.mul_mem_right _ _ m0)
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ m0))) (Ideal.mul_mem_right _ _ hLeftMemSpan))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hLeftMemSpan p hp1))) (Ideal.mul_mem_right _ _ hRightMemSpan)
  ·
    intro ξ hXiCond hXiAux hx _ hRadius hQ
    have hk' := congrArg (MvPolynomial.eval ξ) key
    simp only [map_add, map_mul, map_sub, map_pow, hQ, hXiCond, hXiAux, mul_zero, zero_mul, add_zero,
      zero_pow (Nat.pos_iff_ne_zero.mp hp1)] at hk'
    rw [eval_weightedHomogenize hWeightR ξ hx, eval_weightedHomogenize hWeightRPrime ξ hx] at hk'
    apply hRadius
    set x := ξ (0, 0)
    set t0 := ξ (2, 0) / x
    set s0 := ξ (1, 0) / x ^ a
    have hPowSplit : x ^ (p * δ + D) = x ^ (p * δ + D - 2 * p) * x ^ (2 * p) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hPowSplit] at hk'
    have h5 : x ^ (p * δ + D - 2 * p) *
        (x ^ (2 * p) * evalBivariate2 R t0 s0 + evalBivariate2 R' t0 s0 * MvPolynomial.eval ξ (wittTMinor p)) =
            0 := by
      linear_combination -hk'
    have hRightFactorZero := (mul_eq_zero.mp h5).resolve_left (pow_ne_zero _ hx)
    field_simp
    linear_combination hRightFactorZero

end ArithBounds.Curves2
