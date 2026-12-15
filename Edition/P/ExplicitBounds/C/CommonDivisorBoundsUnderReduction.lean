/- Reading edition
Combines coefficient height estimates and compatibility of norms with reduction to control
the degrees of common divisors of two reduced curve norms outside exceptional primes.
-/

import P.ExplicitBounds.E.ExplicitAdjoinRootNormHouseBound
import P.ExplicitBounds.H.HeightBoundForRankPreservation
import P.ExplicitBounds.S.SylvesterMatrixRankAndGcd
import P.ExplicitBounds.A.ArithmeticEncodingAndHeightEstimates

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section

def resultantDegreeBound (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def curveHeightBound (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * resultantDegreeBound a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * resultantDegreeBound a N + 3)

end

section NumberField4
variable {F : Type} [Field F] [NumberField F]

private theorem log_house_derivative_coeff_le2 {a N : ℕ} {poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]}
    (hG : WeightedMonicFormOverRing a N poly4) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hCoeffHeight6 : ∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative poly4).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  rw [coeff_derivative2, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hi1 := logHouse_natCast_le (F           := F) (i + 1)
    push_cast at hi1 ⊢
    linarith [logHouse_mul_le3 ((i : F)       + 1) (((poly4.coeff (i + 1)).coeff m : 𝓞 F) : F),
      hCoeffHeight6 (i + 1) m]
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
        (show poly4.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero2]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

private theorem log_house_directional_coeff_le {a N : ℕ}
    {poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicFormOverRing a N poly4) (ha : 1 ≤ a) {α β : 𝓞
             F}
    {lam : MvPolynomial (Fin 2) (𝓞 F)} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hCoeffHeight6 : ∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ)
    (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((directionalDerivative3 poly4 α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hLambdaSumNonneg : 0 ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (poly4.coeff i)).coeff m :
        𝓞 F) : F))) ≤ 2 * Λ + ((a : ℝ) * N + N + a) := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (poly4.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logHouse_zero2]
      exact hLambdaSumNonneg
    have hSupportBound := degree_le_of_mem_support hG i (MvPolynomial.mem_support_iff.2 hc)
    have hMSuccLeAN : ((m k : ℕ) : ℝ) + 1 ≤ a * N := by
      norm_cast
      fin_cases k <;> simp at hSupportBound ⊢ <;> omega
    have hAuxEstimate12 := logHouse_natCast_le (F := F) (m k + 1)
    push_cast at hAuxEstimate12 ⊢
    linarith [logHouse_mul_le3 (γ : F)
        ((((poly4.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) * ((m k : F) + 1)),
      logHouse_mul_le3 (((poly4.coeff i).coeff (m + Finsupp.single k 1) : 𝓞 F) : F) ((m k : F) + 1),
      hCoeffHeight6 i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (poly4.coeff (i + 1) *
      ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + ((a : ℝ) * N + N + a) + 2 := by
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_support_le_degree_add_one (lambdaHomogeneous.map (algebraMap (𝓞 F) F))
      rw [MvPolynomial.support_map_of_injective _ (IsFractionRing.injective (𝓞 F) F)] at this
      exact_mod_cast (show lam.support.card ≤ a by omega)
    rw [show ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) by simp,
      ← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hs := logHouse_sum_le lam.support (fun v => (((MvPolynomial.monomial v (lam.coeff v) *
      (poly4.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m : 𝓞 F) : F))
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · have : (0 : ℝ) ≤ a * N := by positivity
      push_cast at hs ⊢
      linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hWitness
    · rw [mul_comm (poly4.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        have hi1 := logHouse_natCast_le (F           := F) (i + 1)
        push_cast at hi1 ⊢
        linarith [logHouse_mul_le3 ((lam.coeff    v : 𝓞 F) : F)
            (((i : F) + 1) * (((poly4.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F)),
          logHouse_mul_le3 ((i : F) + 1) (((poly4.coeff (i + 1)).coeff (m - v) : 𝓞 F) : F),
          hl v, hCoeffHeight6 (i + 1) (m - v)]
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt
          (show poly4.natDegree < i + 1 by rw [hG.natDegree_eq]; omega), house_zero2]
        linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · rw [logHouse_zero2]
      positivity
  have h0 := hT 0 α hα
  have h1 := hT 1 β hβ
  rw [coeff_directional_derivative]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  push_cast at h0 h1 hL ⊢
  have := logHouse_add_le3 (by positivity) (logHouse_add_le3 hLambdaSumNonneg h0 h1) hL
  linarith

end NumberField4

private theorem map_integral_norm_eq_norm {F K : Type} [Field F] [NumberField F] [Field K]
    (f : 𝓞 F →+* K) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : G.Monic)
    (H : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    MvPolynomial.map f (adjoinRootNorm G H) =
      normInAdjoinRoot (G.map (MvPolynomial.map f)) (H.map (MvPolynomial.map f)) :=
  map_adjoin_root_norm _ _ f G H hG

theorem exists_common_divisor_exception :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (cofactor : MvPolynomial (Fin 2) (𝓞 F)) (Λ :
      ℝ), 0 ≤ Λ →
      WeightedMonicFormOverRing a N poly4 → WeightedCurveData a N (mapToField poly4) (α₁ : F) (β₁ : F) (cofactor.map (algebraMap
          (𝓞 F) F)) →
      MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 →
      (∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ
        →
      (∀ m, Real.log (max 1 (house ((cofactor.coeff m : 𝓞 F) : F))) ≤ Λ) →
      ∃ E : ℤ, E ≠ 0 ∧ ArithmeticCore.integerLogHeight E ≤ (curveHeightBound heightConstant3) a N d * (1 + Λ) ∧
        ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ E →
            curveSelectionDegreeBound a N d < p →
          ∀ h : BinaryPolynomial (PrimeFieldClosure p), h ∣ normInAdjoinRoot (reduceModP σ poly4) (derivative (reduceModP σ poly4)) →
            h ∣ normInAdjoinRoot (reduceModP σ poly4) (weightedDirectionalDerivative (reduceModP σ poly4)
                (wittReduction (σ α₁)) (wittReduction (σ
                β₁)) (cofactor.map
              (wittReduction.comp σ))) →
            h.totalDegree + 2 * N < a * N * (N - 1) := by
  intro a N d F _ _ hd poly4 α₁ β₁ cofactor Λ hΛ hFBound hData hDataAux hCoeffHeight6 hAlphaAux hBetaStep hLamStep
  classical
  set cr := heightConstant3 a N d
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  set Δ := adjoinRootNorm poly4 (derivative poly4)
  set Φ := adjoinRootNorm poly4 (directionalDerivative3 poly4 α₁ β₁ cofactor)
  have hMapDelta : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Δ =
      normInAdjoinRoot (poly4.map (MvPolynomial.map f)) (derivative (poly4.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [map_integral_norm_eq_norm f hFBound.monic, Polynomial.derivative_map]
  have hMapPhi : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f Φ =
      normInAdjoinRoot (poly4.map (MvPolynomial.map f))
        (weightedDirectionalDerivative (poly4.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f cofactor)) := by
    intro K _ f
    rw [map_integral_norm_eq_norm f hFBound.monic, map_directional_derivative]
    rfl
  have hMapDeltaF := hMapDelta F (algebraMap (𝓞 F) F)
  have hMapPhiF := hMapPhi F (algebraMap (𝓞 F) F)
  have hFormDeg := hD ▸ discriminant_isHomogeneous hData.form
  have hFormBound := he ▸ resultant_isHomogeneous2 hData.form hData.a1 hData.lambdaHomogeneous (α₁ : F) (β₁ : F)
  have hDeltaHomog : Δ.IsHomogeneous D := is_homogeneous_of_map_injective hinj (hMapDeltaF ▸ hFormDeg)
  have hPhiHomog : Φ.IsHomogeneous e := is_homogeneous_of_map_injective hinj (hMapPhiF ▸ hFormBound)
  have lambdaHomogeneous : cofactor.IsHomogeneous (a - 1) := is_homogeneous_of_map_injective hinj hData.lambdaHomogeneous
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ)
  have hLNonneg : 0 ≤ L := by positivity
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by
    exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  have hCoeffLogLeL : ∀ i m, Real.log (max 1 (house (((poly4.coeff i).coeff m : 𝓞 F) : F))) ≤ L :=
    fun i m => by linarith [hCoeffHeight6 i m]
  have hDerivativeBound := adjoin_root_norm_coeff_log_house_le a N d F hd poly4 (derivative poly4) L hLNonneg hFBound
    ((Polynomial.natDegree_derivative_le poly4).trans (by rw [hFBound.natDegree_eq]; omega))
    (fun i => (derivative_coeff_isHomogeneous hFBound i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hCoeffLogLeL (fun i m => by linarith [log_house_derivative_coeff_le2 hFBound hΛ hCoeffHeight6 i m])
  have hCompanionBound := adjoin_root_norm_coeff_log_house_le a N d F hd poly4 (directionalDerivative3 poly4 α₁ β₁ cofactor) L
    hLNonneg hFBound
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi =>
      directional_derivative_coeff_zero hFBound hi.le)
    (fun i => (directional_derivative_coeff_hom hFBound hData.a1 lambdaHomogeneous α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hCoeffLogLeL (fun i m => log_house_directional_coeff_le hFBound hData.a1 lambdaHomogeneous hΛ hCoeffHeight6
        hAlphaAux hBetaStep hLamStep i m)
  set l : ℝ := (cr : ℝ) * (1 + L)
  have hEllNonneg : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((ArithBounds.dehomogenize P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_eq_dehomogenize_coeff hP k
    exact hm ▸ hb m
  set A := sylvesterMatrix e D (ArithBounds.dehomogenize Δ) (ArithBounds.dehomogenize Φ)
  have hEntryLogLe : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [A, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hDeltaHomog hDerivativeBound _
      · rw [logHouse_zero2]
        exact hEllNonneg
    | right j =>
      simp only [A, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hPhiHomog hCompanionBound _
      · rw [logHouse_zero2]
        exact hEllNonneg
  obtain ⟨E₁, hFirstWithin, hFirstSize, hRankReduction⟩ := exists_rank_preserver_height_bound d F hd (e + D)
      (e + D) A l hEllNonneg hEntryLogLe
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (ArithBounds.dehomogenize Δ).coeff D
  obtain ⟨E₂, hSecondWithin, hSecondSize, hSecondReduction⟩ :=
    exists_rank_preserver_height_bound d F hd 1 1 A₀ l hEllNonneg (fun _ _ => hentry _ _ hDeltaHomog hDerivativeBound D)
  refine ⟨E₁ * E₂, mul_ne_zero hFirstWithin hSecondWithin, ?_, ?_⟩
  ·
    have hS : resultantDegreeBound a N = e + D := by rw [resultantDegreeBound, he, hD]
    set C : ℝ := (cr : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2)
    have hEllLe : l ≤ C * (1 + Λ) := by
      have : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by nlinarith
      calc l ≤ (cr : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
        _ = C * (1 + Λ) := by ring
    have hEDSumNonneg : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have hLogDimLe : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hLogThreeLe : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤
        (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by
        positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : ArithmeticCore.integerLogHeight E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hFirstSize.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : ArithmeticCore.integerLogHeight E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hSecondSize.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((curveHeightBound heightConstant3 a N d : ℕ) : ℝ) = (d : ℝ) *
        (2 * ((e + D : ℕ) : ℝ) + 2) * (C + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [curveHeightBound, hS, C, cr]
      push_cast
      ring
    calc ArithmeticCore.integerLogHeight (E₁ * E₂) ≤ ArithmeticCore.integerLogHeight E₁ + ArithmeticCore.integerLogHeight E₂ :=
        integerLogHeight_mul_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((curveHeightBound heightConstant3 a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG]
        push_cast
        ring
  ·
    intro p _ σ hEAuxBound _ h hLower hAux
    set φp : 𝓞 F →+* PrimeFieldClosure p := wittReduction.comp σ
    have hDivisorCastNe : ∀ E : ℤ, E ∣ E₁ * E₂ → (E : PrimeFieldClosure p) ≠ 0 := fun E hE h0 =>
      hEAuxBound (((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p E).1 h0).trans hE)
    have hMapDeltaResidue : MvPolynomial.map φp Δ = normInAdjoinRoot (reduceModP σ poly4) (derivative (reduceModP σ poly4)) := by
      rw [reduce_eq_map_comp]
      exact hMapDelta (PrimeFieldClosure p) φp
    have hMapPhiResidue : MvPolynomial.map φp Φ = normInAdjoinRoot (reduceModP σ poly4)
        (weightedDirectionalDerivative (reduceModP σ poly4) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (cofactor.map
                 (wittReduction.comp σ))) := by
      rw [reduce_eq_map_comp]
      exact hMapPhi (PrimeFieldClosure p) φp
    rw [← hMapDeltaResidue] at hLower
    rw [← hMapPhiResidue] at hAux
    have hMapDeltaHomog := hDeltaHomog.map φp
    have hMapPhiHomog := hPhiHomog.map φp
    have hcF : (ArithBounds.dehomogenize (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4)))).coeff D ≠
        0 := by
      rwa [← eval_zero_one_eq_coeff_dehomogenize hFormDeg]
    have hEvalDeltaNe : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp Δ) ≠ 0 := by
      rw [eval_zero_one_eq_coeff_dehomogenize hMapDeltaHomog, ← map_dehomogenize, Polynomial.coeff_map]
      intro h0
      have hr := hSecondReduction (PrimeFieldClosure p) φp (hDivisorCastNe E₂ (dvd_mul_left _ _))
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [A₀, h0]
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        refine isUnit_iff_ne_zero.2 ?_
        simpa [A₀, ← Polynomial.coeff_map, map_dehomogenize, hMapDeltaF] using hcF
      rw [hz, Matrix.rank_zero, Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hMappedDeltaPolyNe : ArithBounds.dehomogenize (MvPolynomial.map φp Δ) ≠ 0 := by
      intro h0
      apply hEvalDeltaNe
      rw [eval_zero_one_eq_coeff_dehomogenize hMapDeltaHomog, h0, Polynomial.coeff_zero]
    have hAuxEstimate12 := total_degree_le_nat_degree_dehomogenize hMapDeltaHomog hEvalDeltaNe hLower
    have hD1 := natDegree_common_divisor_add_rank_le (e := e)
      ((nat_degree_dehomogenize_le_total_degree _).trans hMapDeltaHomog.totalDegree_le) hMappedDeltaPolyNe
      ((nat_degree_dehomogenize_le_total_degree _).trans hMapPhiHomog.totalDegree_le) (map_dvd ArithBounds.dehomogenize hLower)
      (map_dvd ArithBounds.dehomogenize hAux)
    have hMapAEq : A.map φp = sylvesterMatrix e D (ArithBounds.dehomogenize (MvPolynomial.map φp Δ))
        (ArithBounds.dehomogenize (MvPolynomial.map φp Φ)) := by
      rw [sylvesterMatrix_map, map_dehomogenize, map_dehomogenize]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvesterMatrix e D
        (ArithBounds.dehomogenize (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))))
        (ArithBounds.dehomogenize (normInAdjoinRoot (mapToField poly4) (weightedDirectionalDerivative (mapToField poly4) (α₁ : F) (β₁ : F)
          (cofactor.map (algebraMap (𝓞 F) F))))) := by
      rw [sylvesterMatrix_map, map_dehomogenize, map_dehomogenize, hMapDeltaF, hMapPhiF]
    have hCompanionPolyNe : ArithBounds.dehomogenize (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0 :=
      fun h0 => hcF (by rw [h0, Polynomial.coeff_zero])
    have hDegreeAux := le_natDegree_gcd_add_sylvester_rank (e := e)
      (Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
        ((nat_degree_dehomogenize_le_total_degree _).trans hFormDeg.totalDegree_le) hcF) hCompanionPolyNe
      ((nat_degree_dehomogenize_le_total_degree _).trans hFormBound.totalDegree_le)
    have hC := nat_degree_gcd_dehomogenize_add_lt hFormDeg hFormBound hData.R hCompanionPolyNe
    have hrank := hRankReduction (PrimeFieldClosure p) φp (hDivisorCastNe E₁ (dvd_mul_right _ _))
    rw [hMapAEq, hAF] at hrank
    omega

end ArithBounds.Curves2
