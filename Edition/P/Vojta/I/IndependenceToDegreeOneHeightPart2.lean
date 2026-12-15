/- Reading edition
Combines independence and denominator estimates with auxiliary hypotheses to derive a
degree-one height bound, choosing a positive scale that satisfies simultaneous
inequalities.
-/

import P.Vojta.W.WittIdentityAndHeightTransferHypotheses
import P.Arithmetic.W.WittEvaluationAndRatioHeightBoundsPart2

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData ArithmeticCore.UniformSelection.SplitGadget Height
open ArithmeticCore.V ArithmeticCore.V.QuotientClosure
open ArithmeticCore.V.QuotientClosure.periodWeightedCopyConstruction ArithmeticCore.V.QuotientClosure.HeightEstimates2
open ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)
open Fintype (card)

private theorem bounded_mono32 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem univariate_coefficient_bound_mono {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : UnivariateCoefficientBound g P) (hg : g ≤ g') : UnivariateCoefficientBound g' P :=
  ⟨h.1.trans hg, fun j => bounded_mono32 (h.2 j) hg⟩

private theorem period_representation_bound_mono4 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : PeriodRepresentation γ ι ζ φ} (h : periodRepresentationBound g 𝒜)
    (hg : g ≤ g') : periodRepresentationBound g' 𝒜 :=
  ⟨bounded_mono32 h.1 hg, univariate_coefficient_bound_mono h.2.1 hg, fun f i => univariate_coefficient_bound_mono (h.2.2.1 f i) hg,
    fun f => univariate_coefficient_bound_mono (h.2.2.2 f) hg⟩

section BasicProperties
variable {M x y i j : ℕ}
private theorem add_le_pow_max_add_one2 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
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

private theorem le_growth_of_le_pow_of_le_hundred (hG : IsGrowthFunction a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hHundredLeSq : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hHundredLeSq)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_shifted_pow2 (hG : IsGrowthFunction a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_pow_of_le_hundred hG hE hx

private theorem monotone_iterate_growth (hG : IsGrowthFunction a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_shifted_pow2 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem growth_le_iterate_succ_of_le_iterate (hG : IsGrowthFunction a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_shifted_iterate_pow_one_of_le_iterate {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_shifted_iterate_pow_one_of_le_param {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end OrderedLevels

private theorem degree_one_complexity_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G')
    {s n k d cardGamma sizeBound16 firstGrowth Hc g1 IsPlaneNorm thirdGrowth km midLevel : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (hCommLe : cardGamma ≤ s)
    (hsa : sizeBound16 = s + a) (hFactorsEq : firstGrowth = s + n * k)
    (hHcDef2 : Hc = ArithmeticCore.GridBoundary.Height5.quotientHeightConstant G sizeBound16) (hg1 : g1 = Hc + sizeBound16 + n * k)
    (hPlaneLe : IsPlaneNorm ≤ G g1) (hSuppDef : thirdGrowth = G firstGrowth + sizeBound16)
    (hKmDef : km = G thirdGrowth + IsPlaneNorm + 2 * d * sizeBound16 * sizeBound16 + d * sizeBound16 + 2 * sizeBound16 + k + 1)
    (hg3 : midLevel = km + G firstGrowth + 8 * (sizeBound16 * sizeBound16) + 8 * sizeBound16 + 8) :
    G midLevel + (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G' s := by
  have hG : IsGrowthFunction a G := hS.1
  have mono := monotone_iterate_growth (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hkLeIterZero : k ≤ G^[0] s := hk
  have hsaLeIterOne : sizeBound16 ≤ G^[1] s := by
    rw [hsa]
    exact le_iterate_succ_of_le_shifted_pow2 hG 0 (by norm_num)
      (add_le_pow_max_add_one2 (by omega) (le_shifted_iterate_pow_one_of_le_iterate hs0) (le_shifted_iterate_pow_one_of_le_param le_rfl))
  have hTermLeIterOne : firstGrowth ≤ G^[1] s := by
    rw [hFactorsEq]
    exact le_iterate_succ_of_le_shifted_pow2 hG 0 (by norm_num) (add_le_pow_max_add_one2 (by omega) (le_shifted_iterate_pow_one_of_le_iterate hs0)
      (mul_le_pow_add3 (le_shifted_iterate_pow_one_of_le_param hn) (le_shifted_iterate_pow_one_of_le_iterate hkLeIterZero)))
  have hGLeIterTwo : G firstGrowth ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate hG hTermLeIterOne
  have hGsaLeIterTwo : G sizeBound16 ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate hG hsaLeIterOne
  have hsaLeIterTwo : sizeBound16 ≤ G^[2] s := hsaLeIterOne.trans (mono (by norm_num))
  have hkLeIterTwo : k ≤ G^[2] s := hkLeIterZero.trans (mono (by norm_num))
  have hTwoLeBaseTwo : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le_shifted_iterate_pow_one_of_le_iterate (a := a) hsaLeIterTwo
  have hGsaPowBound := le_shifted_iterate_pow_one_of_le_iterate (a := a) hGsaLeIterTwo
  have hQuadPowBound := add_le_pow_max_add_one2 hTwoLeBaseTwo (add_le_pow_max_add_one2 hTwoLeBaseTwo p1 pS) (mul_le_pow_add3 pS pS)
  have hMulPowBound := mul_le_pow_add3 hGsaPowBound hQuadPowBound
  have hFactorPowBound := add_le_pow_max_add_one2 hTwoLeBaseTwo (add_le_pow_max_add_one2 hTwoLeBaseTwo p1 hMulPowBound) (mul_le_pow_add3 pS pS)
  have hHcPowBound := add_le_pow_max_add_one2 hTwoLeBaseTwo (mul_le_pow_add3 (add_le_pow_max_add_one2 hTwoLeBaseTwo pS p1) hFactorPowBound) hMulPowBound
  have hHcEq : Hc = (sizeBound16 + 1) * (1 + G sizeBound16 * (1 + sizeBound16 + sizeBound16 * sizeBound16) + sizeBound16 * sizeBound16) +
      G sizeBound16 * (1 + sizeBound16 + sizeBound16 * sizeBound16) := by rw [hHcDef2]; rfl
  have hgLeIterThree : g1 ≤ G^[3] s := by
    rw [hg1, hHcEq]
    exact le_iterate_succ_of_le_shifted_pow2 hG 2 (by norm_num) (add_le_pow_max_add_one2 hTwoLeBaseTwo (add_le_pow_max_add_one2 hTwoLeBaseTwo hHcPowBound pS)
      (mul_le_pow_add3 (le_shifted_iterate_pow_one_of_le_param hn) (le_shifted_iterate_pow_one_of_le_iterate hkLeIterTwo)))
  have hStepLeIterThree : thirdGrowth ≤ G^[3] s := by
    rw [hSuppDef]
    exact le_iterate_succ_of_le_shifted_pow2 hG 2 (by norm_num) (add_le_pow_max_add_one2 hTwoLeBaseTwo (le_shifted_iterate_pow_one_of_le_iterate hGLeIterTwo) pS)
  have hBoundLeIterFour : IsPlaneNorm ≤ G^[4] s := hPlaneLe.trans (growth_le_iterate_succ_of_le_iterate hG hgLeIterThree)
  have hGStepLeIterFour : G thirdGrowth ≤ G^[4] s := growth_le_iterate_succ_of_le_iterate hG hStepLeIterThree
  have hsaLeIterFour : sizeBound16 ≤ G^[4] s := hsaLeIterOne.trans (mono (by norm_num))
  have hkLeIterFour : k ≤ G^[4] s := hkLeIterZero.trans (mono (by norm_num))
  have hsLeIterFour : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hAuxLeIterFour : cardGamma ≤ G^[4] s := hCommLe.trans (hs0.trans (mono (by norm_num)))
  have hTwoLeBaseFour : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have hdIterFour := le_shifted_iterate_pow_one_of_le_param (G := G) (s := s) (i := 4) hd
  have hsaPowFour := le_shifted_iterate_pow_one_of_le_iterate (a := a) hsaLeIterFour
  have hkmLeIterFive : km ≤ G^[5] s := by
    rw [hKmDef]
    have t1 := add_le_pow_max_add_one2 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate hGStepLeIterFour) (le_shifted_iterate_pow_one_of_le_iterate hBoundLeIterFour)
    have t2 := add_le_pow_max_add_one2 hTwoLeBaseFour t1 (mul_le_pow_add3 (mul_le_pow_add3 (mul_le_pow_add3 r2 hdIterFour) hsaPowFour) hsaPowFour)
    have hSumPowFour := add_le_pow_max_add_one2 hTwoLeBaseFour (add_le_pow_max_add_one2 hTwoLeBaseFour t2 (mul_le_pow_add3 hdIterFour hsaPowFour)) (mul_le_pow_add3 r2 hsaPowFour)
    exact le_iterate_succ_of_le_shifted_pow2 hG 4 (by norm_num) (add_le_pow_max_add_one2 hTwoLeBaseFour (add_le_pow_max_add_one2 hTwoLeBaseFour hSumPowFour (le_shifted_iterate_pow_one_of_le_iterate hkLeIterFour)) r1)
  have x1 := add_le_pow_max_add_one2 hTwoLeBaseFour (mul_le_pow_add3 (mul_le_pow_add3 r2 hdIterFour) (le_shifted_iterate_pow_one_of_le_iterate hAuxLeIterFour)) r1
  have hTotalPowFour := add_le_pow_max_add_one2 hTwoLeBaseFour (mul_le_pow_add3 (mul_le_pow_add3 r2 (add_le_pow_max_add_one2 hTwoLeBaseFour hdIterFour r1)) (le_shifted_iterate_pow_one_of_le_iterate hBoundLeIterFour)) r1
  have hProdLeIterFive : (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[5] s :=
    le_iterate_succ_of_le_shifted_pow2 hG 4 (by norm_num) (mul_le_pow_add3 x1 (mul_le_pow_add3 hTotalPowFour (le_shifted_iterate_pow_one_of_le_iterate hsLeIterFour)))
  have hGFactorsLeIterFive : G firstGrowth ≤ G^[5] s := hGLeIterTwo.trans (mono (by norm_num))
  have hBoundLeIterFive : sizeBound16 ≤ G^[5] s := hsaLeIterOne.trans (mono (by norm_num))
  have hTwoLeBase : 2 ≤ a + G^[5] s + 2 := by omega
  have hEightLeCube : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left hTwoLeBase 3
    norm_num at this
    exact this
  have hStepBound := le_shifted_iterate_pow_one_of_le_iterate (a := a) hBoundLeIterFive
  have hCompLeIterSix : midLevel ≤ G^[6] s := by
    rw [hg3]
    exact le_iterate_succ_of_le_shifted_pow2 hG 5 (by norm_num) (add_le_pow_max_add_one2 hTwoLeBase (add_le_pow_max_add_one2 hTwoLeBase (add_le_pow_max_add_one2 hTwoLeBase (add_le_pow_max_add_one2 hTwoLeBase
      (le_shifted_iterate_pow_one_of_le_iterate hkmLeIterFive) (le_shifted_iterate_pow_one_of_le_iterate hGFactorsLeIterFive)) (mul_le_pow_add3 hEightLeCube (mul_le_pow_add3 hStepBound hStepBound))) (mul_le_pow_add3 hEightLeCube hStepBound)) hEightLeCube)
  have hGCompLeIterSeven : G midLevel ≤ G^[7] s := growth_le_iterate_succ_of_le_iterate hG hCompLeIterSix
  have hProdLeIterSeven : (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[7] s :=
    hProdLeIterFive.trans (mono (by norm_num))
  have hSumLeIterEight : G midLevel + (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * s) ≤ G^[8] s :=
    le_iterate_succ_of_le_shifted_pow2 hG 7 (by norm_num) (add_le_pow_max_add_one2 (by omega) (le_shifted_iterate_pow_one_of_le_iterate hGCompLeIterSeven) (le_shifted_iterate_pow_one_of_le_iterate hProdLeIterSeven))
  exact (hSumLeIterEight.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

private theorem pow_mul_le_pow_of_add_le {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem exists_scale_satisfying_bounds {P P' sz d cardGamma IsPlaneNorm : ℕ} {δ scaleFactor22 : ℝ} (hP : 1 ≤ P)
    (hSizePos5 : 1 ≤ sz) (hOneLeSizeDelta : 1 ≤ (sz : ℝ) * δ) (hOneLeScaled : 1 ≤ (P : ℝ) * scaleFactor22)
    (hProdLe27 : P * (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) ≤ P') :
    ∃ heightConst5 : ℝ, 1 ≤ P' * heightConst5 ∧ 0 < heightConst5 ∧ heightConst5 ≤ 1 ∧ heightConst5 ≤ scaleFactor22 ∧ 2 * d * cardGamma * heightConst5 ≤ scaleFactor22 ∧
      ((d : ℝ) + 1) * IsPlaneNorm * heightConst5 ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := ⟨_, rfl⟩
  have hBPos : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have hBPosReal : (0 : ℝ) < B := by exact_mod_cast hBPos
  have hBEq : (B : ℝ) = P * (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := by
    rw [hB]; push_cast; ring
  have hFactorPos : 0 < scaleFactor22 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have hSzGeOne : (1 : ℝ) ≤ sz := by exact_mod_cast hSizePos5
  have hPGeOne : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * IsPlaneNorm + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) hSzGeOne
  have hPMulGeOne : (1 : ℝ) ≤ P * (2 * d * cardGamma + 1) :=
    one_le_mul_of_one_le_of_one_le hPGeOne (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ scaleFactor22 / (2 * d * cardGamma + 1) := by
    rw [div_le_div_iff₀ hBPosReal (by positivity), one_mul, hBEq]
    have h1 : (1 : ℝ) * (2 * d * cardGamma + 1) * 1 ≤
        (P * scaleFactor22) * (2 * d * cardGamma + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self hFactorPos.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hBPosReal, one_mul]
    exact_mod_cast hB ▸ hProdLe27
  · rw [div_le_one hBPosReal]; exact_mod_cast hBPos
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * IsPlaneNorm + 1) := by
      rw [div_le_div_iff₀ hBPosReal (by positivity), one_mul, hBEq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * IsPlaneNorm + 1) * 1 ≤
          (P * (2 * d * cardGamma + 1)) * (2 * (d + 1) * IsPlaneNorm + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2

theorem independence_to_degree_one_height : DegreeOnePeriodReduction := by
  intro a G G' hS hScaleUpper merge jacobianMatrix input output quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn hkBound4 hK5 hImp hsize hcover hOneLeSizeDelta hSizeLower6 hQAux7
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hHouseBounds : HouseBoundsStatement := period_height_bounds
  obtain ⟨-, -, denominator⟩ := arithmetic_bounds_of_house_bounds period_height_bounds
  have hSizePos5 : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hOneLeSizeDelta; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hCardGammaLeSize : card γ ≤ sz := by omega
  obtain ⟨sizeBound16, hsa⟩ : ∃ sizeBound16 : ℕ, sizeBound16 = sz + a := ⟨_, rfl⟩
  have hSizeLeEnlarged : sz ≤ sizeBound16 := by omega
  have hCardGammaLeEnlarged : card γ ≤ sizeBound16 := by omega
  have hCardSumLeEnlarged : card (σ ⊕ ν) ≤ sizeBound16 := by rw [Fintype.card_sum]; omega
  obtain ⟨firstGrowth, hFactorsEq⟩ : ∃ firstGrowth : ℕ, firstGrowth = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, hDenBound, hCofBound, hnum, hpres⟩ :=
    jacobianMatrix γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e firstGrowth hW (by omega) (period_representation_bound_mono4 hcover (by omega))
  obtain ⟨thirdGrowth, hSuppDef⟩ : ∃ thirdGrowth : ℕ, thirdGrowth = G firstGrowth + sizeBound16 := ⟨_, rfl⟩
  obtain ⟨Hc, hHcDef2⟩ : ∃ Hc : ℕ, Hc = ArithmeticCore.GridBoundary.Height5.quotientHeightConstant G sizeBound16 := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + sizeBound16 + n * k := ⟨_, rfl⟩
  obtain ⟨IsPlaneNorm, hMerge, hPlaneLe⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, hKmDef⟩ : ∃ km : ℕ, km = G thirdGrowth + IsPlaneNorm + 2 * d * sizeBound16 * sizeBound16 + d * sizeBound16 + 2 * sizeBound16 + k + 1 :=
    ⟨_, rfl⟩
  have hGSupportLeKm : G thirdGrowth ≤ km := by omega
  have hKAddOneLeKm : k + 1 ≤ km := by omega
  have hKmPos : 0 < km := by omega
  have hMergeBoundLeKm : (IsPlaneNorm : ℝ) ≤ km := by exact_mod_cast (show IsPlaneNorm ≤ km by omega)
  have hScaledCardSumLeKm : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * sizeBound16 * sizeBound16 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hCardSumLeEnlarged) hSizeLeEnlarged
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have hDegreeCardGammaLeKm : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * sizeBound16 := Nat.mul_le_mul_left _ hCardGammaLeEnlarged
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have hKmCastPos : (0 : ℝ) < km := by exact_mod_cast hKmPos
  have hInvKmLeHalfDelta : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ hKmCastPos two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨midLevel, hg3⟩ : ∃ midLevel : ℕ, midLevel = km + G firstGrowth + 8 * (sizeBound16 * sizeBound16) + 8 * sizeBound16 + 8 := ⟨_, rfl⟩
  have hCardSum : n + km + d + e + card (Option γ) + card (GridBoundary (σ ⊕ ν) φ) + card (HasTranscendenceBound ζ φ) +
      card (Option σ) ≤ midLevel := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (sizeBound16 * sizeBound16) := by
      have := Nat.mul_le_mul (show card φ ≤ sizeBound16 by omega) (show card ζ ≤ sizeBound16 by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (sizeBound16 * sizeBound16) := by omega
    omega
  have hCardOptionAddDLe : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨scaleFactor22, hOneLeScaled, hSolution⟩ := hScaleUpper (Option γ) (GridBoundary (σ ⊕ ν) φ) (HasTranscendenceBound ζ φ) (Option σ) den
    num GridBoundary.coordinate8 (.inr (.inr 0)) n km d e midLevel Q r hCardOptionAddDLe hn hKmPos hCardSum
    (bounded_mono32 hDenBound (by omega)) (fun l => bounded_mono32 (hnum l) (by omega)) hQAux7
  have hE := degree_one_complexity_le_forward_growth hS (cardGamma := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) hCardGammaLeSize hsa hFactorsEq hHcDef2 hg1 hMerge hSuppDef hKmDef hg3
  have hProdLe27 : (Q + 2) ^ G midLevel * (2 * d * card γ + 1) * ((2 * (d + 1) * IsPlaneNorm + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact pow_mul_le_pow_of_add_le hE
  have hOneLeScaleProduct : 1 ≤ (((Q + 2) ^ G midLevel : ℕ) : ℝ) * scaleFactor22 := by push_cast; exact hOneLeScaled
  obtain ⟨heightConst5, hScaleSpec, hScalePos, hScaleLeOne, hLeDiv, hMulLe, hSmallDelta⟩ :=
    exists_scale_satisfying_bounds (Nat.one_le_pow _ _ (by omega)) hSizePos5 hOneLeSizeDelta hOneLeScaleProduct hProdLe27
  refine ⟨heightConst5, by push_cast at hScaleSpec; exact hScaleSpec, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc hTMul hThetaHeightBound hD hDenSpec hβ hfin hinf horder
  have hDiscLeScaleJ : onePlusLogAbsDiscriminant F ≤ heightConst5 * J := hdisc
  have hOneLeDisc : 1 ≤ onePlusLogAbsDiscriminant F := (hHouseBounds F).1
  have hJPos : 0 < J := pos_of_mul_pos_right (by linarith) hScalePos.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left hJPos.le hScaleLeOne
    linarith
  have hDiscLeJ : onePlusLogAbsDiscriminant F ≤ J := hDiscLeScaleJ.trans (mul_le_of_le_one_left hJPos.le hScaleLeOne)
  have hHeightNonneg : ∀ x : 𝓞 F, 0 ≤ logHouse x := fun x => ((hHouseBounds F).2 x 0).2.2.2.1
  have hIntCast : ∀ m : ℤ, logHouse (m : 𝓞 F) = integerLogHeight m := fun m => ((hHouseBounds F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have hCZeroJLeSizeJ : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right hSizeLower6 hJPos.le
  have hSizeJLeEnlargedJ : (sz : ℝ) * J ≤ sizeBound16 * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hSizeLeEnlarged) hJPos.le
  have hcHeight : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left hJPos.le hScaleLeOne)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (hTMul l).trans hCZeroJLeSizeJ
  have hHeightLe : ht ϑ ≤ sz * J := hThetaHeightBound.trans hCZeroJLeSizeJ
  have hquot : ∀ P, UnivariateCoefficientBound sz P → ht (evalCoeffPoly c t ϑ P / evaluationHom2 c t 𝒜.D) ≤ Hc * J :=
    fun P hP => hHcDef2 ▸ ArithmeticCore.GridBoundary.Height5.ht_div_evalParamsVars_le quot (bounded_mono32 hcover.1 hSizeLeEnlarged)
      (univariate_coefficient_bound_mono hP hSizeLeEnlarged) hCardGammaLeEnlarged hCardSumLeEnlarged c t ϑ J hJ1 hcHeight (fun l => (htJ l).trans hSizeJLeEnlargedJ)
      (hHeightLe.trans hSizeJLeEnlargedJ)
  have hz : ∀ f i, ht (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have hBetaQuotSpec : ∀ f, evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D ≠ 0 ∧
      ht (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨denC, numC, hDenCPos, hDenCBound, hyc⟩ := denominator F γ c
  obtain ⟨denT, numT, hDenTPos, hDenTBound, hNumTSpec⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (heightConst5 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, heightConst5 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (hTMul l).trans hCZeroJLeSizeJ
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hLogDenCLe : Real.log denC ≤ d * (Fintype.card γ * (heightConst5 * J)) := by
    rw [← hdR]; exact hDenCBound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have hNumCHeightLe : ∀ g, logHouse (numC g) ≤ 2 * d * (Fintype.card γ * (heightConst5 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have hLogDenTLe : Real.log denT ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact hDenTBound.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have hNumTHeightLe : ∀ l, logHouse (numT l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (hNumTSpec l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have hDenCHeightEqLog : logHouse (denC : 𝓞 F) = Real.log denC := by
    rw [← integer_log_height_nat_cast_of_pos denC hDenCPos, ← hIntCast]; norm_cast
  have hDenTHeightEqLog : logHouse (denT : 𝓞 F) = Real.log denT := by
    rw [← integer_log_height_nat_cast_of_pos denT hDenTPos, ← hIntCast]; norm_cast
  have hNumTBoundLeKmJ : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right hScaledCardSumLeKm hJPos.le
    linarith
  obtain ⟨nn, ww, auxiliaryData, gg, U, M, μ, upperBound, heightBound, hNormEq, hyg, hNuLe, hNuPrime, hU, hMuLeHi, hMBound, hRewrite, hMuDivPos, hS0, hAuxiliaryCompatibility,
    hnorm⟩ :=
    hPlaneLe F hd J (fun f i => evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D)
      (fun f => evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) pa pb hDiscLeJ hz hBetaQuotSpec hfin hinf
  obtain ⟨nonzeroIndex, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hUpperBoundNonneg : 0 ≤ upperBound := (hHeightNonneg _).trans (hNormEq nonzeroIndex true).2.1
  have hHeightBoundNonneg : 0 ≤ heightBound := (hHeightNonneg _).trans (hyg nonzeroIndex).1
  let x : GridBoundary (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (denT : 𝓞 F) numT)
    (Sum.elim
      (fun q => if q.2 = 2 then auxiliaryData q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : HasTranscendenceBound ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let combinedCoords : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (denC : 𝓞 F) numC
  let τ : GridBoundary (σ ⊕ ν) φ ⊕ HasTranscendenceBound ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then heightBound / J else if q.2 = 3 then (km : ℝ) else upperBound / J)
        (fun j => if j = 0 then (km : ℝ) else logHouse M / J)))
    (fun o => o.elim (km : ℝ) fun _ => upperBound / J)
  have hxd : ∀ f s, x (GridBoundary.exists_shift_large_norm_denominator f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = auxiliaryData f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (numC g) = algebraMap (𝓞 F) F (denC : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (numT l) = algebraMap (𝓞 F) F (denT : 𝓞 F) * t l
      rw [map_natCast]; exact (hNumTSpec l).1) hDenSpec
  dsimp only at hP
  obtain ⟨pointWitness, -, hPointSpec⟩ := hP
  have hEvalWeightsEq := fun j s => sections_of_period_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (evaluationHom2 c t 𝒜.D)
    (fun f => evalCoeffPoly c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f true)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (auxiliaryData f : F) * nn f true ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have hWeightedSum : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (GridBoundary.exists_shift_large_norm_denominator f false)) ^ (n * k) /
        (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hProdBetaNeZero : ∏ f, evalCoeffPoly c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hMapNeZero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine pointWitness.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero (Nat.cast_ne_zero.mpr hDenCPos.ne'))
    · exact isUnit_iff_ne_zero.mpr (hMapNeZero (Nat.cast_ne_zero.mpr hDenTPos.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hMapNeZero (hNormEq f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hU)
      · exact isUnit_iff_ne_zero.mpr (hMapNeZero hMBound)
    · rw [hEvalWeightsEq, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hProdBetaNeZero hS0)
  have hden : algebraMap (𝓞 F) F (evaluationHom2 c' x den) =
      evaluationHom2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    coe_eval_params_and_vars _ _ _
  have hrel := (hPointSpec hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change evaluationHom2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D) := ((hNormEq f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hEvalWeightsEq, hEvalWeightsEq, hS, hWeightedSum]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalCoeffPoly c t ϑ (𝒜.β f)) * hAuxiliaryCompatibility⟩
  have hMergeBoundJLeKmJ : (IsPlaneNorm : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right hMergeBoundLeKm hJPos.le
  have hcHeight : 2 * ((d : ℝ) * (Fintype.card γ * (heightConst5 * J))) ≤ scaleFactor22 * J := by
    have := mul_le_mul_of_nonneg_right hMulLe hJPos.le
    linear_combination this
  have hDenCBoundNonneg : 0 ≤ (d : ℝ) * (Fintype.card γ * (heightConst5 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have hDenNum : BoundedRationalSpecialization den num km scaleFactor22 J c' combinedCoords τ (denC : ℤ) := by
    refine ⟨hDiscLeScaleJ.trans (mul_le_mul_of_nonneg_right ?_ hJPos.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hLeDiv
    · intro o
      cases o with
      | none =>
        change logHouse (denC : 𝓞 F) ≤ scaleFactor22 * J
        rw [hDenCHeightEqLog]
        linear_combination hLogDenCLe + hDenCBoundNonneg + hcHeight
      | some g =>
        change logHouse (numC g) ≤ scaleFactor22 * J
        linear_combination hNumCHeightLe g + hcHeight
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse (denT : 𝓞 F) ≤ km * J
          rw [hDenTHeightEqLog]
          linear_combination hLogDenTLe + hpost + hNumTBoundLeKmJ
        | some l =>
          exact ⟨(hNumTHeightLe l).trans hNumTBoundLeKmJ, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f false) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f false).2.1
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse (nn f true) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hNormEq f true).2.1
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse (auxiliaryData f) ≤ heightBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact (hyg f).1
          · change heightBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuPrime.trans hMergeBoundJLeKmJ
        · refine ⟨?_, le_rfl⟩
          change logHouse (gg f) ≤ km * J
          exact (hyg f).2.trans hMergeBoundJLeKmJ
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change logHouse U ≤ km * J
          exact hMuLeHi.trans hMergeBoundJLeKmJ
        · refine ⟨?_, ?_⟩
          · change logHouse M ≤ logHouse M / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']
          · change logHouse M / J ≤ km
            rw [div_le_iff₀ hJPos]
            exact (hRewrite.trans (mul_le_mul_of_nonneg_left hDiscLeJ (Nat.cast_nonneg IsPlaneNorm))).trans hMergeBoundJLeKmJ
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change logHouse μ ≤ km * J
          exact hMuDivPos.trans hMergeBoundJLeKmJ
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change logHouse (ww f s i) ≤ upperBound / J * J
            rw [div_mul_cancel₀ _ hJPos.ne']; exact ((hNormEq f s).2.2 i).2
          · change upperBound / J ≤ km
            rw [div_le_iff₀ hJPos]; exact hNuLe.trans hMergeBoundJLeKmJ
    · intro h0
      have hEvalDenZero : evaluationHom2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, hEvalDenZero, map_zero])
    · intro l
      change evaluationHom2 c' x den * w' l = evaluationHom2 c' x (num l)
      apply inj
      rw [map_mul, hden, coe_eval_params_and_vars]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr hDenCPos.ne', ?_⟩
      rw [integer_log_height_nat_cast_of_pos denC hDenCPos]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hJPos.le hScaleLeOne)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right hDegreeCardGammaLeKm hJPos.le
      linear_combination hLogDenCLe + h1 + h2
  have hHeightSumNonneg : 0 ≤ logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J) := by
    have := hHeightNonneg M
    positivity
  have hScaledHeightSumLe : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J ≤
      integerLogHeight (Algebra.norm ℤ (combinedCoords (.inl (.inr (.inr 0))))) := by
    change _ ≤ integerLogHeight (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) + 1 / km) * J =
        d * logHouse M + d * (heightBound + ((n * k : ℕ) : ℝ) * upperBound) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * logHouse M ≤ d * (IsPlaneNorm * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left hRewrite (Nat.cast_nonneg d)
    have hScaledDiscLe : ((d : ℝ) + 1) * IsPlaneNorm * onePlusLogAbsDiscriminant F ≤ ((d : ℝ) + 1) * IsPlaneNorm * (heightConst5 * J) :=
      mul_le_mul_of_nonneg_left hDiscLeScaleJ (by positivity)
    have h_c : ((d : ℝ) + 1) * IsPlaneNorm * heightConst5 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hSmallDelta hJPos.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hInvKmLeHalfDelta hJPos.le
    linear_combination hnorm + horder + h_a + hScaledDiscLe + h_c + h_e
  have hPrimeCondition : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (denC : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p), WeightedCopyFamily p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) GridBoundary.coordinate8 (.inr (.inr 0)) τ
        (logHouse M / J + heightBound / J + ((n * k : ℕ) : ℝ) * (upperBound / J)) e km := by
    intro p _ hp hpNotDvdDenCInt s
    have hpNotDvdDenC : ¬ p ∣ denC := fun h => hpNotDvdDenCInt (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (denC : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (denC : WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)).coeff 0 =
          WittVector.constantCoeff (denC : WittVector p (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => hpNotDvdDenC ((CharP.cast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p denC).mp h0)
    have hu : s (denC : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hApplied := independent_section_bound hI denC numC (fun g => (hyc g).1) s _ hu
    have himp := hImp p (by omega) _ hApplied
    have hNormalizedCoords : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (numC g)) := fun g => by
      change s (numC g) = s (denC : 𝓞 F) * (↑hsN.unit⁻¹ * s (numC g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (GridBoundary.exists_shift_large_norm_denominator f true)) ≤ upperBound / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ heightBound / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ upperBound / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨nonzeroIndex⟩
    exact input γ σ ν ζ φ 𝒜 n k e thirdGrowth den cof num hn hW hpres (by omega)
      (period_representation_bound_mono4 hcover (by omega)) (bounded_mono32 hDenBound (by omega))
      (bounded_mono32 hCofBound (by omega)) (fun l => bounded_mono32 (hnum l) (by omega)) p (s ∘ c') _
      hNormalizedCoords himp τ (upperBound / J) (heightBound / J) (div_nonneg hUpperBoundNonneg hJPos.le) hτ km hGSupportLeKm
  have hRhoEstimate := hSolution F hd J _ c' combinedCoords τ (denC : ℤ) hDenNum hHeightSumNonneg hScaledHeightSumLe hPrimeCondition
  exact bounded_relation_of_homogeneous hHouseBounds _ (denT : 𝓞 F) (Nat.cast_ne_zero.mpr hDenTPos.ne')
    (fun l => numT (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (hNumTSpec (.inl l)).1) hRhoEstimate

end ArithmeticCore.V.FourPointHypotheses
