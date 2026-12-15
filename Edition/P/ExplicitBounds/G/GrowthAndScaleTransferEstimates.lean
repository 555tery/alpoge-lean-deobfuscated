/- Reading edition
Bounds composite complexity expressions by successive growth iterates and constructs a
positive scale satisfying simultaneous upper bounds and a reciprocal lower bound.
-/

import P.ExplicitBounds.O.OrderedProjectiveEstimateStages
import P.ExplicitBounds.H.HeightBoundForEvaluatedPolynomialRatios

namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
    NumberField Module _root_.StatementData
  Height ArithmeticCore.V.Vojta
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

theorem bounded_mono12 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem univariate_coefficient_bound_mono {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : UnivariateCoefficientBound g P) (hg : g ≤ g') : UnivariateCoefficientBound g' P :=
  ⟨h.1.trans hg, fun j => bounded_mono12 (h.2 j) hg⟩

theorem presentation_bound_mono {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : MonicEquationData γ ι ζ φ} (h :
    EffectiveChain.complexityBounded g 𝒜)
    (hg : g ≤ g') : EffectiveChain.complexityBounded g' 𝒜 :=
  ⟨bounded_mono12 h.1 hg, univariate_coefficient_bound_mono h.2.1 hg, fun f i => univariate_coefficient_bound_mono (h.2.2.1 f i) hg,
    fun f => univariate_coefficient_bound_mono (h.2.2.2 f) hg⟩

section BasicProperties
variable {M x y i j : ℕ}
private theorem add_le_pow_max_succ (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add3 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end BasicProperties

section OrderedLevels
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le_growth_of_le_pow_of_exp_le_hundred (hG : AdmissibleGrowth a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hHundredLeSq : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hHundredLeSq)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_shifted_pow (hG : AdmissibleGrowth a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_pow_of_exp_le_hundred hG hE hx

private theorem growth_iterates_monotone (hG : AdmissibleGrowth a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_shifted_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem growth_apply_le_next_iterate (hG : AdmissibleGrowth a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_shifted_iterate_pow_one {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem parameter_le_shifted_iterate_pow_one {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end OrderedLevels

theorem composite_growth_add_product_le_forward {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G')
    {s n k d card3 shifted2 firstGrowth Hc g1 IsPlaneNorm thirdGrowth km nextGrowth : ℕ} (hn : n ≤ a) (hd :
        d ≤ a) (hk : k ≤ s) (hCommLe : card3 ≤ s)
    (hsa : shifted2 = s + a) (hFirstEq4 : firstGrowth = s + n * k)
    (hHcEq : Hc = ProjectiveEstimates.PolynomialEstimates3.QuotientBounds.evaluatedRatioHeightBound G shifted2)
        (hg1 : g1 = Hc + shifted2 + n * k)
    (hWeightLe6 : IsPlaneNorm ≤ G g1) (hThirdEq : thirdGrowth = G firstGrowth + shifted2)
    (hKmEq : km = G thirdGrowth + IsPlaneNorm + 2 * d * shifted2 * shifted2 + d * shifted2 + 2 * shifted2 + k + 1)
    (hg3 : nextGrowth = km + G firstGrowth + 8 * (shifted2 * shifted2) + 8 * shifted2 + 8) :
    G nextGrowth + (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G' s := by
  have hG : AdmissibleGrowth a G := hS.1
  have mono := growth_iterates_monotone (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hkLeIterZero : k ≤ G^[0] s := hk
  have hsaLeIterOne : shifted2 ≤ G^[1] s := by
    rw [hsa]
    exact le_iterate_succ_of_le_shifted_pow hG 0 (by norm_num)
      (add_le_pow_max_succ (by omega) (le_shifted_iterate_pow_one hs0) (parameter_le_shifted_iterate_pow_one le_rfl))
  have hTermLeIterOne : firstGrowth ≤ G^[1] s := by
    rw [hFirstEq4]
    exact le_iterate_succ_of_le_shifted_pow hG 0 (by norm_num) (add_le_pow_max_succ (by omega) (le_shifted_iterate_pow_one hs0)
      (mul_le_pow_add3 (parameter_le_shifted_iterate_pow_one hn) (le_shifted_iterate_pow_one hkLeIterZero)))
  have hGLeIterTwo : G firstGrowth ≤ G^[2] s := growth_apply_le_next_iterate hG hTermLeIterOne
  have hGsaLeIterTwo : G shifted2 ≤ G^[2] s := growth_apply_le_next_iterate hG hsaLeIterOne
  have hsaLeIterTwo : shifted2 ≤ G^[2] s := hsaLeIterOne.trans (mono (by norm_num))
  have hkLeIterTwo : k ≤ G^[2] s := hkLeIterZero.trans (mono (by norm_num))
  have hTwoLeBaseTwo : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le_shifted_iterate_pow_one (a := a) hsaLeIterTwo
  have hGsaPowBound := le_shifted_iterate_pow_one (a := a) hGsaLeIterTwo
  have hQuadPowBound := add_le_pow_max_succ hTwoLeBaseTwo (add_le_pow_max_succ hTwoLeBaseTwo p1 pS) (mul_le_pow_add3 pS pS)
  have hMulPowBound := mul_le_pow_add3 hGsaPowBound hQuadPowBound
  have hFactorPowBound := add_le_pow_max_succ hTwoLeBaseTwo (add_le_pow_max_succ hTwoLeBaseTwo p1 hMulPowBound) (mul_le_pow_add3 pS pS)
  have hHcPowBound := add_le_pow_max_succ hTwoLeBaseTwo (mul_le_pow_add3 (add_le_pow_max_succ hTwoLeBaseTwo
      pS p1) hFactorPowBound) hMulPowBound
  have hHcEq2 : Hc = (shifted2 + 1) * (1 + G shifted2 * (1 + shifted2 + shifted2 * shifted2) + shifted2 * shifted2) +
      G shifted2 * (1 + shifted2 + shifted2 * shifted2) := by rw [hHcEq]; rfl
  have hgLeIterThree : g1 ≤ G^[3] s := by
    rw [hg1, hHcEq2]
    exact le_iterate_succ_of_le_shifted_pow hG 2 (by norm_num) (add_le_pow_max_succ hTwoLeBaseTwo
        (add_le_pow_max_succ hTwoLeBaseTwo hHcPowBound pS)
      (mul_le_pow_add3 (parameter_le_shifted_iterate_pow_one hn) (le_shifted_iterate_pow_one hkLeIterTwo)))
  have hStepLeIterThree : thirdGrowth ≤ G^[3] s := by
    rw [hThirdEq]
    exact le_iterate_succ_of_le_shifted_pow hG 2 (by norm_num) (add_le_pow_max_succ hTwoLeBaseTwo
        (le_shifted_iterate_pow_one hGLeIterTwo) pS)
  have hBoundLeIterFour : IsPlaneNorm ≤ G^[4] s := hWeightLe6.trans (growth_apply_le_next_iterate hG hgLeIterThree)
  have hGStepLeIterFour : G thirdGrowth ≤ G^[4] s := growth_apply_le_next_iterate hG hStepLeIterThree
  have hsaLeIterFour : shifted2 ≤ G^[4] s := hsaLeIterOne.trans (mono (by norm_num))
  have hkLeIterFour : k ≤ G^[4] s := hkLeIterZero.trans (mono (by norm_num))
  have hsLeIterFour : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hAuxLeIterFour : card3 ≤ G^[4] s := hCommLe.trans (hs0.trans (mono (by norm_num)))
  have hTwoLeBaseFour : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have hdIterFour := parameter_le_shifted_iterate_pow_one (G := G) (s := s) (i := 4) hd
  have hsaPowFour := le_shifted_iterate_pow_one (a := a) hsaLeIterFour
  have hkmLeIterFive : km ≤ G^[5] s := by
    rw [hKmEq]
    have t1 := add_le_pow_max_succ hTwoLeBaseFour (le_shifted_iterate_pow_one hGStepLeIterFour)
        (le_shifted_iterate_pow_one hBoundLeIterFour)
    have t2 := add_le_pow_max_succ hTwoLeBaseFour t1 (mul_le_pow_add3 (mul_le_pow_add3
        (mul_le_pow_add3 r2 hdIterFour) hsaPowFour) hsaPowFour)
    have hSumPowFour := add_le_pow_max_succ hTwoLeBaseFour (add_le_pow_max_succ hTwoLeBaseFour t2
        (mul_le_pow_add3 hdIterFour hsaPowFour)) (mul_le_pow_add3 r2 hsaPowFour)
    exact le_iterate_succ_of_le_shifted_pow hG 4 (by norm_num) (add_le_pow_max_succ hTwoLeBaseFour
        (add_le_pow_max_succ hTwoLeBaseFour hSumPowFour (le_shifted_iterate_pow_one hkLeIterFour)) r1)
  have x1 := add_le_pow_max_succ hTwoLeBaseFour (mul_le_pow_add3 (mul_le_pow_add3 r2 hdIterFour)
      (le_shifted_iterate_pow_one hAuxLeIterFour)) r1
  have hTotalPowFour := add_le_pow_max_succ hTwoLeBaseFour (mul_le_pow_add3 (mul_le_pow_add3 r2
      (add_le_pow_max_succ hTwoLeBaseFour hdIterFour r1)) (le_shifted_iterate_pow_one hBoundLeIterFour)) r1
  have hProdLeIterFive : (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[5] s :=
    le_iterate_succ_of_le_shifted_pow hG 4 (by norm_num) (mul_le_pow_add3 x1 (mul_le_pow_add3 hTotalPowFour
        (le_shifted_iterate_pow_one hsLeIterFour)))
  have hGFactorsLeIterFive : G firstGrowth ≤ G^[5] s := hGLeIterTwo.trans (mono (by norm_num))
  have hBoundLeIterFive : shifted2 ≤ G^[5] s := hsaLeIterOne.trans (mono (by norm_num))
  have hTwoLeBase : 2 ≤ a + G^[5] s + 2 := by omega
  have hEightLeCube : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left hTwoLeBase 3
    norm_num at this
    exact this
  have hStepBound := le_shifted_iterate_pow_one (a := a) hBoundLeIterFive
  have hCompLeIterSix : nextGrowth ≤ G^[6] s := by
    rw [hg3]
    exact le_iterate_succ_of_le_shifted_pow hG 5 (by norm_num) (add_le_pow_max_succ hTwoLeBase
        (add_le_pow_max_succ hTwoLeBase (add_le_pow_max_succ hTwoLeBase (add_le_pow_max_succ hTwoLeBase
      (le_shifted_iterate_pow_one hkmLeIterFive) (le_shifted_iterate_pow_one hGFactorsLeIterFive))
          (mul_le_pow_add3 hEightLeCube (mul_le_pow_add3 hStepBound hStepBound)))
          (mul_le_pow_add3 hEightLeCube hStepBound)) hEightLeCube)
  have hGCompLeIterSeven : G nextGrowth ≤ G^[7] s := growth_apply_le_next_iterate hG hCompLeIterSix
  have hProdLeIterSeven : (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[7] s :=
    hProdLeIterFive.trans (mono (by norm_num))
  have hSumLeIterEight : G nextGrowth + (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[8] s :=
    le_iterate_succ_of_le_shifted_pow hG 7 (by norm_num) (add_le_pow_max_succ (by omega)
        (le_shifted_iterate_pow_one hGCompLeIterSeven) (le_shifted_iterate_pow_one hProdLeIterSeven))
  exact (hSumLeIterEight.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem pow_mul_le_pow_of_add_le {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem exists_scale_of_product_bound {P P' sz d card3 IsPlaneNorm : ℕ} {δ ratio2 : ℝ} (hP : 1 ≤ P)
    (hSizePos3 : 1 ≤ sz) (hSizeDelta : 1 ≤ (sz : ℝ) * δ) (hProdGe : 1 ≤ (P : ℝ) * ratio2)
    (hProdLe8 : P * (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) ≤ P') :
    ∃ ratioMin : ℝ, 1 ≤ P' * ratioMin ∧ 0 < ratioMin ∧ ratioMin ≤ 1 ∧ ratioMin ≤ ratio2 ∧ 2 * d * card3 * ratioMin ≤ ratio2 ∧
      ((d : ℝ) + 1) * IsPlaneNorm * ratioMin ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := ⟨_, rfl⟩
  have hBPos : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have hBPosReal : (0 : ℝ) < B := by exact_mod_cast hBPos
  have hBEq : (B : ℝ) = P * (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := by
    rw [hB]; push_cast; ring
  have hFactorPos : 0 < ratio2 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have hSzGeOne : (1 : ℝ) ≤ sz := by exact_mod_cast hSizePos3
  have hPGeOne : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * IsPlaneNorm + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hSzGeOne
  have hPMulGeOne : (1 : ℝ) ≤ P * (2 * d * card3 + 1) :=
    one_le_mul_of_one_le_of_one_le hPGeOne (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ ratio2 / (2 * d * card3 + 1) := by
    rw [div_le_div_iff₀ hBPosReal (by positivity), one_mul, hBEq]
    have h1 : (1 : ℝ) * (2 * d * card3 + 1) * 1 ≤
        (P * ratio2) * (2 * d * card3 + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self hFactorPos.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hBPosReal, one_mul]
    exact_mod_cast hB ▸ hProdLe8
  · rw [div_le_one hBPosReal]; exact_mod_cast hBPos
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * IsPlaneNorm + 1) := by
      rw [div_le_div_iff₀ hBPosReal (by positivity), one_mul, hBEq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * IsPlaneNorm + 1) * 1 ≤
          (P * (2 * d * card3 + 1)) * (2 * (d + 1) * IsPlaneNorm + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end ArithBounds.ProjectiveEstimates.OrderedLevels
