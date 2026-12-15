/- Reading edition
Combines local power series approximation, auxiliary polynomial vanishing and explicit
height estimates to control weighted orders of j(j − 1728) at selected finite places.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria
import P.Arithmetic.N.NumberFieldHeightUnderExtension

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module PowerSeries Height

private def doubleExponential2 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma doubleExp_pos (k : ℕ) : 0 < doubleExponential2 k := by
  unfold doubleExponential2
  positivity

private lemma log_doubleExp (k : ℕ) : log (doubleExponential2 k : ℝ) = 2 ^ k * log 2 := by
  unfold doubleExponential2
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  ring

private lemma pow_mul_log_two_le_log {k p : ℕ} (hp : doubleExponential2 k ≤ p) : 2 ^ k * log 2 ≤ log p := by
  have hpos : (0 : ℝ) < (doubleExponential2 k : ℝ) := by exact_mod_cast doubleExp_pos k
  have hle : (doubleExponential2 k : ℝ) ≤ p := by exact_mod_cast hp
  rw [← log_doubleExp]
  exact Real.log_le_log hpos hle

private lemma ten_pow_forty_five_le_log {p : ℕ} (hp : hugePrimeThreshold ≤ p) : (10 : ℝ) ^ 45 ≤ log p := by
  have hp' : doubleExponential2 160 ≤ p := hp
  have h1 := pow_mul_log_two_le_log hp'
  have h2 : (10 : ℝ) ^ 45 ≤ 2 ^ 160 * log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  linarith

private lemma ht_algebraMap_eq (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have thetaLevel : (algebraMap F L ∘ ![x, 1]) = ![algebraMap F L x, 1] := by
    funext i
    fin_cases i <;> simp
  have hlog : logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← thetaLevel, ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map]
  have hk : (0 : ℝ) < finrank F L := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, hlog, ← Module.finrank_mul_finrank ℚ F L]
  push_cast
  field_simp

private lemma jInv_baseChange2 {F L : Type} [Field F] [Field L] [Algebra F L]
    (W : WeierstrassCurve F) : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := by
  rw [jInv2, jInv2, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
    map_div₀, map_pow]

private lemma valuation_1728_of_six_unit2 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (h6 : w.valuation L (6 : L) = 1) :
    w.valuation L (1728 : L) = 1 := by
  have hTwoLe2 : w.valuation L (2 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have hValThree : w.valuation L (3 : L) ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L (2 : L) * w.valuation L (3 : L) = 1 := by
    rw [← map_mul]
    norm_num
    exact h6
  have h2 : w.valuation L (2 : L) = 1 := by
    refine le_antisymm hTwoLe2 ?_
    by_contra hlt
    rw [not_le] at hlt
    have : w.valuation L (2 : L) * w.valuation L (3 : L) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' hValThree) hlt
    rw [h23] at this
    exact lt_irrefl _ this
  have : (1728 : L) = 6 ^ 3 * 2 ^ 3 := by norm_num
  rw [this, map_mul, map_pow, map_pow, h6, h2]
  simp

private lemma order_j_product_eq_order_sub {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (j : L) (j₀ : ℤ) (h6 : w.valuation L (6 : L) = 1) (hj0 : j₀ = 0 ∨ j₀ = 1728)
    (hApprox2 : w.valuation L (j - j₀) < 1) : projectiveVanishingOrder w (j * (j - 1728)) = projectiveVanishingOrder w (j - j₀) := by
  have h1728 := valuation_1728_of_six_unit2 w h6
  rcases hj0 with rfl | rfl
  · have hClosed4 : w.valuation L j < 1 := by simpa using hApprox2
    have hsub : w.valuation L (j - 1728) =    1 := by
      rw [(w.valuation L).map_sub_swap,
        (w.valuation L).map_sub_eq_of_lt_left (by rw [h1728]; exact hClosed4), h1728]
    simp only [projectiveVanishingOrder, map_mul, hsub, mul_one, Int.cast_zero, sub_zero]
  · have hClosed4 : w.valuation L (j - 1728) < 1 := by simpa using hApprox2
    have hj : w.valuation L j = 1 := by
      have : j = 1728 + (j - 1728) := by ring
      rw [this, (w.valuation L).map_add_eq_of_lt_left  (by rw [h1728]; exact hClosed4), h1728]
    simp only [projectiveVanishingOrder, map_mul, hj, one_mul]
    push_cast
    rfl

private lemma mul_order_le_of_valuation_le_pow {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {z s : L} (M : ℕ) (hz : z ≠ 0)
    (h : w.valuation L z ≤ w.valuation L s ^ M) : (M : ℤ) * projectiveVanishingOrder w s ≤ projectiveVanishingOrder w z := by
  have hzAux2 : w.valuation L z ≠ 0 := by simpa using hz
  have hvs : w.valuation L s ^ M ≠ 0 := by
    intro h0
    exact hzAux2 (le_antisymm (h0 ▸ h) zero_le)
  have hlog := (WithZero.log_le_log hzAux2 hvs).mpr h
  rw [WithZero.log_pow, nsmul_eq_mul] at hlog
  simp only [projectiveVanishingOrder]
  linarith

private lemma weighted_j_orders_le_eval_height {L : Type} [Field L] [NumberField L] (hSumAux2 : PositiveOrderSumHeightBound)
    (hEAux : LocalEvaluationOfFormalVanishing) (p M : ℕ) (H : ℝ) (P : MvPolynomial (Fin 2) ℚ) (j j' : L)
    (S : Finset (HeightOneSpectrum (𝓞 L)))
    (hS : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧ IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧
      w.valuation L (6 : L) = 1 ∧ w.valuation L (j - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (j' - j₀ - (trunc μ φ).eval (j - j₀)) ≤ w.valuation L (j - j₀) ^ μ)
    (hP : HasBoundedIntegerCoeffs H P) (hEvalZero : VanishesAlongAdaptedLifts p M P)
    (hNonzero : MvPolynomial.aeval ![j, j'] P ≠ 0) :
    (M : ℝ) * ∑ w ∈ S, (projectiveVanishingOrder w (j * (j - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) ≤
      logHeight₁ (MvPolynomial.aeval ![j, j'] P) := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_) (hSumAux2 L _ S hNonzero)
  obtain ⟨j₀, u, φ, hMult, hAlong, h6, hApprox2, hint, hcong⟩ := hS w hw
  have hj0 : j₀ = 0 ∨ j₀ = 1728 := by
    obtain ⟨a, b, θ, h | h⟩ := hMult
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hDivEq2 := hEvalZero L j₀ u φ hMult hAlong
  have hVal2 := hEAux L w P H M j₀ φ j j' hP hDivEq2 hint hApprox2 hcong
  have hValEq := mul_order_le_of_valuation_le_pow w M hNonzero hVal2
  rw [order_j_product_eq_order_sub w j j₀ h6 hj0 hApprox2]
  have hN : 0 ≤ log (Ideal.absNorm w.asIdeal : ℝ) := log_natCast_nonneg _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hN
  refine le_trans ?_ (le_max_left _ _)
  exact_mod_cast hValEq

private lemma small_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l))) / 10 ^ 9 ≤
      h / 5000 + l ^ 3 := by
  have hlog : Real.log (99999 + 1) ≤ 99999 + 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hLower25 : (102 : ℝ) ≤ l := le_trans (by norm_num) hl
  have hll : 102 * l ≤ l * l := by nlinarith
  have hLogBound9 : l * l ≤ l ^ 3 := by nlinarith
  have e1 : 10 ^ 11 * l + 2 * Real.log (99999 + 1) + 99999 * (h + (h + 100 * l)) ≤
      199998 * h + 100009999900 * l + 200000 := by
    norm_num at hlog ⊢
    linarith
  have e2 : (h / 5000 + l ^ 3) * 10 ^ 9 = 200000 * h + 1000000000 * l ^ 3 := by ring
  rw [div_le_iff₀ (by norm_num), e2]
  linarith

private lemma large_degree_height_estimate (h l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) (hh : 0 ≤ h) :
    (10 ^ 33 * l + 2 * Real.log (2 * 10 ^ 8 + 1) + 2 * 10 ^ 8 * (h + (h + 100 * l))) /
      (3 * 10 ^ 15) ≤ h / 5000 + l ^ 3 := by
  have hlog : Real.log (2 * 10 ^ 8 + 1) ≤ 2 * 10 ^ 8 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 10 ^ 8 + 1 by norm_num)
    linarith
  have hLowerBound : 0 ≤ l := le_trans (by positivity) hl
  have hLogTwo3 : (10 : ℝ) ^ 90 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 45) ^ 2 := by norm_num
      _ ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hl 2
  have hLogBound9 : (10 : ℝ) ^ 90 * l ≤ l ^ 3 := by
    have e : l ^ 3 = l ^ 2 * l := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hLogTwo3 hLowerBound
  rw [div_le_iff₀ (by positivity)]
  have e1 : (h / 5000 + l ^ 3) * (3 * 10 ^ 15) = 6 * 10 ^ 11 * h + 3 * 10 ^ 15 * l ^ 3 := by ring
  have e2 : (2 * 10 ^ 8 : ℝ) * (h + (h + 100 * l)) = 4 * 10 ^ 8 * h + 2 * 10 ^ 10 * l := by ring
  rw [e1, e2]
  have hPowerEstimate5 : (1 : ℝ) ≤ l := le_trans (by norm_num) hl
  linarith

private lemma coefficient_error_le_cube (l : ℝ) (hl : (10 : ℝ) ^ 45 ≤ l) :
    (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l) ≤ l ^ 3 := by
  have hLowerBound : 0 ≤ l := le_trans (by positivity) hl
  have hlog : Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) ≤ 10 ^ 33 * l := by
    have h1 := Real.log_le_sub_one_of_pos (x := 4 * (2 * 10 ^ 8 + 1) ^ 2) (by norm_num)
    have h2 : (4 * (2 * 10 ^ 8 + 1) ^ 2 - 1 : ℝ) ≤ 10 ^ 33 * 10 ^ 45 := by norm_num
    have h3 : (10 : ℝ) ^ 33 * 10 ^ 45 ≤ 10 ^ 33 * l := by gcongr
    linarith
  have hll : (10 : ℝ) ^ 90 ≤ l * l := by
    have := mul_le_mul hl hl (by positivity) hLowerBound
    have e : (10 : ℝ) ^ 45 * 10 ^ 45 = 10 ^ 90 := by norm_num
    linarith
  calc (2 * (2 * 10 ^ 8) : ℝ) * (Real.log (4 * (2 * 10 ^ 8 + 1) ^ 2) + 10 ^ 33 * l)
      ≤ (2 * (2 * 10 ^ 8) : ℝ) * (10 ^ 33 * l + 10 ^ 33 * l) := by gcongr
    _ ≤ 10 ^ 90 * l := by nlinarith
    _ ≤ (l * l) * l := by gcongr
    _ = l ^ 3 := by ring

private lemma valuation_six_of_six_mul_prime_unit {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (h : w.valuation L (6 * p : L) = 1) :
    w.valuation L (6 : L) = 1 := by
  have h6 : w.valuation L (6 : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (6 : 𝓞 L)
    exact_mod_cast this
  have hp : w.valuation L (p : L) ≤ 1 := by
    have := w.valuation_le_one (K := L) (p : 𝓞 L)
    exact_mod_cast this
  rw [map_mul] at h
  refine le_antisymm h6 ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt hp
  rw [h] at this
  exact lt_irrefl _ this

@[expose] public section

theorem exceptional_j_bound_of_aux_polys : HeightBoundOfAuxiliaryPolynomials := by
  intro hGrowth6 hAC hControl hMAux8 hComparison36 hSumAux2 hAux8 hPairSpec8 hAuxiliaryPolynomials hEAux hCB hcSpec2 hSBasic hBalance hFirstStep hEq11 F L _ _ _ _ _ W p T S ξ
    hΔ hp hpc hξ hT hS
  by_cases hUpper : ht (jInv2 W) ≤ log p ^ 3
  · exact Or.inl hUpper
  right
  have hl := ten_pow_forty_five_le_log hpc
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hFifth : 5 ≤ p := by
    by_contra hlt
    have h4 : (p : ℝ) ≤ 4 := by exact_mod_cast (by omega : p ≤ 4)
    have h1 : log (p : ℝ) ≤ log 4 := Real.log_le_log (by linarith) h4
    have h2 : log (4 : ℝ) ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : (4 : ℝ) < 10 ^ 45 := by norm_num
    linarith
  obtain ⟨B, hB0, hBDegree, hBc, hMatVec⟩ := hAuxiliaryPolynomials hAC hAux8 hPairSpec8 p hp hpc
  obtain ⟨A, hAConditions, hCeilBound3, hAv, hAB⟩ := hSBasic hAC hControl hMAux8 hAux8 hPairSpec8 hCB hcSpec2 p B hp hpc hB0 hBDegree
  clear hpc
  have hLogHeight2 : 0 ≤ log (p : ℝ) := by linarith [show (0 : ℝ) < 10 ^ 45 by positivity]
  have hpos : 0 ≤ ht (jInv2 W) := by
    have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
    linarith [not_le.mp hUpper]
  have hJ3 : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := jInv_baseChange2 W
  have hDeltaMapNe : (W.baseChange L).Δ ≠ 0 := by
    change (W.map (algebraMap F L)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).mpr hΔ
  have hScaledRankLe : ht (algebraMap F L (jInv2 W)) = ht (jInv2 W) := ht_algebraMap_eq F L (jInv2 W)
  have hHtTorsion : ht (torsionInvariant (W.baseChange L) p T) ≤ ht (jInv2 W) + 100 * log p := by
    have := hGrowth6 L (W.baseChange L) p T hDeltaMapNe hp hFifth hT
    rwa [hJ3, hScaledRankLe] at this
  have hS' : ∀ w ∈ S, ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), isSpecialJPrimeSlope p j₀ u ∧
      IsNormalizedSchwarzianSolution (j₀ : L) u φ ∧ w.valuation L (6 : L) = 1 ∧
      w.valuation L (algebraMap F L (jInv2 W) - j₀) < 1 ∧
      (∀ μ, w.valuation L (coeff μ φ) ≤ 1) ∧
      ∀ μ, w.valuation L (torsionInvariant (W.baseChange L) p T - j₀ -
        (trunc μ φ).eval (algebraMap F L (jInv2 W) - j₀)) ≤
          w.valuation L (algebraMap F L (jInv2 W) - j₀) ^ μ := by
    intro w hw
    obtain ⟨j₀, u, φ, hm, ha, hc, hμ⟩ := hComparison36 F L W p T w ξ hΔ hp hFifth hT hξ (hS w hw)
    rw [hJ3] at hc hμ
    exact ⟨j₀, u, φ, hm, ha, valuation_six_of_six_mul_prime_unit w p (hS w hw).1, hc, fun μ => (hμ μ).1,
      fun μ => (hμ μ).2⟩
  have hsum : (∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W * (jInv2 W - 1728))) : ℝ) *
      log (Ideal.absNorm w.asIdeal)) = ∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W) *
        (algebraMap F L (jInv2 W) - 1728)) : ℝ) * log (Ideal.absNorm w.asIdeal) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [hsum]
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hCases : ∀ (P : MvPolynomial (Fin 2) ℚ) (M D : ℕ) (H : ℝ), 0 < M → 1 ≤ H →
      (∀ i, P.degreeOf i ≤ D) → HasBoundedIntegerCoeffs H P → VanishesAlongAdaptedLifts p M P →
      MvPolynomial.aeval ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P ≠ 0 →
      (∑ w ∈ S, (projectiveVanishingOrder w (algebraMap F L (jInv2 W) * (algebraMap F L (jInv2 W) - 1728)) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
          (Real.log H + 2 * Real.log (D + 1) +
            D * (ht (jInv2 W) + (ht (jInv2 W) + 100 * log p))) / M := by
    intro P M D H hM hH hNatDegEq hPc hPApply hNonzero
    have k1_2 := weighted_j_orders_le_eval_height hSumAux2 hEAux p M H P _ _ S hS' hPc hPApply hNonzero
    have k2 := hEq11 L P D H (algebraMap F L (jInv2 W)) (torsionInvariant (W.baseChange L) p T) hH hNatDegEq hPc
    rw [hScaledRankLe] at k2
    have hLower8 : logHeight₁ (MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) =
        finrank ℚ L * ht (MvPolynomial.aeval
          ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) := by
      unfold ht
      field_simp
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hD0 : (0 : ℝ) ≤ D := by positivity
    have hFirstTerm : ht (MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] P) ≤
        Real.log H + 2 * Real.log (D + 1) + D * (ht (jInv2 W) + (ht (jInv2 W) + 100 * log p)) :=
      k2.trans (by nlinarith [hHtTorsion])
    rw [div_le_div_iff₀ hDegPos hMr]
    nlinarith [mul_le_mul_of_nonneg_left hFirstTerm hDegPos.le]
  have hBAux : ∀ i, B.degreeOf i ≤ 99999 := fun i => by have := hBDegree i; omega
  have hOneLeH : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 11 := one_le_pow₀ hp1
  have hEntropyLe : (1 : ℝ) ≤ (p : ℝ) ^ 10 ^ 33 := one_le_pow₀ hp1
  by_cases hBAux5 : MvPolynomial.aeval ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] B = 0
  · by_cases hAProp : MvPolynomial.aeval
        ![algebraMap F L (jInv2 W), torsionInvariant (W.baseChange L) p T] A = 0
    · exfalso
      have hBoundAux13 : HasBoundedIntegerCoeffs ((p : ℝ) ^ 10 ^ 33) B := fun m => by
        obtain ⟨z, hz, hzb⟩ := hBc m
        exact ⟨z, hz, hzb.trans (pow_le_pow_right₀ hp1 (by norm_num))⟩
      obtain ⟨f, hfNeZero2, hFrameEstimate, hfz⟩ := hFirstStep A B (2 * 10 ^ 8) ((p : ℝ) ^ 10 ^ 33) hEntropyLe hAB hAConditions
        (fun i => (hBAux i).trans (by norm_num)) hCeilBound3 hBoundAux13
      have hfEq := hfz L _ _ hAProp hBAux5
      have hFSpec : Polynomial.aeval (jInv2 W) f = 0 := by
        apply (algebraMap F L).injective
        rw [← Polynomial.aeval_algebraMap_apply, map_zero]
        exact hfEq
      have hRoot5 := hBalance F f (jInv2 W) hfNeZero2 hFSpec
      obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hfNeZero2
      have hSPos3 : 0 < ∑ i ∈ f.support, |(f.coeff i : ℝ)| := by
        refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => abs_nonneg _) hi)
        exact abs_pos.mpr (by exact_mod_cast Polynomial.mem_support_iff.mp hi)
      have hlog := Real.log_le_log hSPos3 hFrameEstimate
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
      push_cast at hlog
      have := coefficient_error_le_cube (log p) hl
      norm_num at this hlog
      linarith [not_le.mp hUpper]
    · refine (hCases A (3 * 10 ^ 15) (2 * 10 ^ 8) _ (by norm_num) hEntropyLe hAConditions hCeilBound3 hAv hAProp).trans ?_
      rw [Real.log_pow]
      push_cast
      have := large_degree_height_estimate (ht (jInv2 W)) (log p) hl hpos
      linarith
  · refine (hCases B (10 ^ 9) 99999 _ (by norm_num) hOneLeH hBAux hBc hMatVec hBAux5).trans ?_
    rw [Real.log_pow]
    push_cast
    have := small_degree_height_estimate (ht (jInv2 W)) (log p) hl hpos
    linarith

end

end ArithmeticResults
