/- Reading edition
Combines integer logarithmic height inequalities and nonvanishing of reduced power
products with integral size estimates to establish norm bounds for the auxiliary
assignment.
-/

import P.Arithmetic.A.AuxiliaryRelationDataAndBounds
import P.Arithmetic.R.RelationDegreeAndHouseBounds

noncomputable section
namespace ArithmeticCore.F
open NumberField Module ArithmeticCore.HeightElimination
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

namespace AssignmentNormEstimates
variable {F : Type} [Field F] [NumberField F]

theorem log_abs_le_integer_log_height2 (n : ℤ) : Real.log |(n : ℝ)| ≤ integerLogHeight n := by
  rcases eq_or_ne n 0 with rfl | h
  · simp [integerLogHeight]
  · exact Real.log_le_log (abs_pos.mpr (by exact_mod_cast h)) (le_max_right _ _)

theorem integer_log_height_eq_log_abs_of_ne_zero3 (n : ℤ) (h : n ≠ 0) : integerLogHeight n = Real.log |(n : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
  unfold integerLogHeight; rw [max_eq_right h1]

theorem integer_log_height_le_of_log_abs_le (n : ℤ) (h : n ≠ 0) {B : ℝ} (hB : Real.log |(n : ℝ)| ≤ B) : integerLogHeight n ≤ B := by
  rw [integer_log_height_eq_log_abs_of_ne_zero3 n h]; exact hB

theorem integer_log_height_pow_le3 (x : ℤ) (k : ℕ) : integerLogHeight (x ^ k) ≤ k * integerLogHeight x := by
  induction k with
  | zero => simp [integerLogHeight]
  | succ k ih =>
    rw [pow_succ]
    have := logHeight_mul_le2 (x ^ k) x
    push_cast
    linarith

theorem integer_log_height_mul_five_le (a b c e f : ℤ) : integerLogHeight (a * b * c * e * f) ≤ integerLogHeight a + integerLogHeight b + integerLogHeight c + integerLogHeight e + integerLogHeight f := by
  have := logHeight_mul_le2 (a * b * c * e) f
  have := logHeight_mul_le2 (a * b * c) e
  have := logHeight_mul_le2 (a * b) c
  have := logHeight_mul_le2 a b
  linarith

theorem prod_pow_ex_sub_one_ne_zero {r : ℕ} {u : Fin (r ^ 2 + 1) → 𝓞 F} (h : ∏ j, u j ^ ex r j ≠ 0) :
    ∏ j, u j ^ (ex r j - 1) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff] at h ⊢
  intro j hj
  have hj' := h j hj
  rcases Nat.eq_zero_or_pos (ex r j) with he | he
  · rw [he]; simp
  · exact pow_ne_zero _ (fun h0 => hj' (by rw [h0]; exact zero_pow he.ne'))

end AssignmentNormEstimates

open AssignmentNormEstimates in
theorem assignment_norm_bounds_of_closure : AssignmentNormBoundsReduction := by
  intro hL F _ _ r hr δ X R hB hδ hh
  have Lmul : ∀ x y : 𝓞 F, logHouse (x * y) ≤ logHouse x + logHouse y := fun x y => (hL F x y).1
  have hLogNormBounds : ∀ x : 𝓞 F, x ≠ 0 → 0 ≤ logNorm2 x ∧ logNorm2 x ≤ finrank ℚ F * logHouse x :=
    fun x hx => (hL F x x).2.2.2.2.2.1 hx
  have hLogNormMul : ∀ x y : 𝓞 F, x ≠ 0 → y ≠ 0 → logNorm2 (x * y) = logNorm2 x + logNorm2 y :=
    fun x y => (hL F x y).2.2.2.2.2.2.1
  have Lint : ∀ n : ℤ, logHouse (n : 𝓞 F) = integerLogHeight n := fun n => ((hL F 0 0).2.2.2.2.2.2.2 n).1
  have hOneLeLD : (1 : ℝ) ≤ onePlusLogAbsDiscriminant F := one_le_lD2 F
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hTwoLeRealR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hRealRNeZero : (r : ℝ) ≠ 0 := by positivity
  have hInvRMulR : (r : ℝ)⁻¹ * r = 1 := inv_mul_cancel₀ hRealRNeZero
  have hInvRNonneg : (0 : ℝ) ≤ (r : ℝ)⁻¹ := inv_nonneg.mpr (by linarith)
  have hInvRLeHalf : (r : ℝ)⁻¹ ≤ 1 / 2 := by nlinarith [mul_nonneg hInvRNonneg (sub_nonneg.mpr hTwoLeRealR)]
  have e2 : (2 : ℝ) / r = 2 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hSixDivR : (6 : ℝ) / r = 6 * (r : ℝ)⁻¹ := by rw [div_eq_mul_inv]
  have hE : (cubicDegreeBound2 (finrank ℚ F) : ℝ) = 100 * ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    simp only [cubicDegreeBound2]; push_cast; ring
  have hcF : (auxParamThreshold (finrank ℚ F) r : ℝ) =
      100 * ((cubicDegreeBound2 (finrank ℚ F) : ℝ) + ((finrank ℚ F : ℝ) + 1) * (r : ℝ) ^ 4) := by
    simp only [auxParamThreshold]; push_cast; ring
  have hRankAddOneLeCube : (finrank ℚ F : ℝ) + 1 ≤ ((finrank ℚ F : ℝ) + 1) ^ 3 := by
    have := pow_nonneg hD.le 2
    have := pow_nonneg hD.le 3
    nlinarith
  have hLinearLeBezout : 100 * ((finrank ℚ F : ℝ) + 1) ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) := by rw [hE]; linarith
  have hRLeFourth : (r : ℝ) ≤ (r : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ r := by linarith
    calc (r : ℝ) = (r : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (r : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  have hRFourthNonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 := by positivity
  have hBezoutLeMulLD : (cubicDegreeBound2 (finrank ℚ F) : ℝ) ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) * onePlusLogAbsDiscriminant F :=
    le_mul_of_one_le_right (by positivity) hOneLeLD
  have hRankMulFourthLDNonneg : (0 : ℝ) ≤ (finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F) := by positivity
  have hPowFourLeMul : (r : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F := le_mul_of_one_le_right hRFourthNonneg hOneLeLD
  have hRRankLeFourthRank : (r : ℝ) * finrank ℚ F ≤ (r : ℝ) ^ 4 * finrank ℚ F :=
    mul_le_mul_of_nonneg_right hRLeFourth hD.le
  have hBoundLeMulLD : (auxParamThreshold (finrank ℚ F) r : ℝ) ≤ (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F := by
    exact le_mul_of_one_le_right (by positivity) hOneLeLD
  have hHeightNonneg : (0 : ℝ) ≤ StatementData.ht X := le_trans (by positivity) hh

  have hRealRankNeZero : (finrank ℚ F : ℝ) ≠ 0 := hD.ne'
  have hLDNonneg : (0 : ℝ) ≤ onePlusLogAbsDiscriminant F := by linarith
  have hOneLeBezout : (1 : ℝ) ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) := by linarith
  obtain ⟨hna, hnb, hnc, hsa, hSb, hSc⟩ := R.hn
  have hM1 : R.M₁ ≠ 0 := by
    unfold AuxiliaryArithmeticData.M₁
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hsa) (pow_ne_zero _ hSb))
      hna) hnb) hnc
  have hμ : R.μ ≠ 0 := mul_ne_zero hSc hM1
  have hMuCastNeZero : (R.μ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hCastMOneNeZero : (R.M₁ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hM1
  have zc : auxVarValues R AuxVar2.c = (R.μ : 𝓞 F) * R.M₁ * R.c := rfl
  have hAssignMEqMuSq : auxVarValues R AuxVar2.m = (R.μ : 𝓞 F) ^ 2 := rfl
  have hEnergyEqPhi : auxVarValues R AuxVar2.energy = R.φ := rfl
  have hAssignProdA : auxVarValues R AuxVar2.prodA = ((R.μ * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * (R.a * R.ζ ^ r) := by
    have hARelation : (R.hInPolar : 𝓞 F) * R.a = R.U * R.a₂ := R.hARelation
    show (R.μ : 𝓞 F) * R.U * R.a₁ = _
    simp only [AuxiliaryArithmeticData.a₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ζ ^ r * (R.hbStep : 𝓞 F) ^ r * R.nb * R.hNormHeight2)) * hARelation
  have hAssignProdB : auxVarValues R AuxVar2.base_specialization =
      ((R.μ * R.toRatSubalgebra ^ r * R.hInPolar * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) * ((R.c - R.a) * R.ξ ^ r) := by
    have hIdentity5 : (R.nb : 𝓞 F) * (R.c - R.a) = R.V * R.b₂ := R.hIdentity5
    show (R.μ : 𝓞 F) * R.V * R.b₁ = _
    simp only [AuxiliaryArithmeticData.b₁]; push_cast
    linear_combination (-((R.μ : 𝓞 F) * R.ξ ^ r * (R.toRatSubalgebra : 𝓞 F) ^ r * R.hInPolar * R.hNormHeight2)) * hIdentity5
  have hMZeroHeightBound : integerLogHeight R.M₀ ≤ ((finrank ℚ F : ℝ) + cubicDegreeBound2 (finrank ℚ F)) * onePlusLogAbsDiscriminant F :=
    integer_log_height_le_of_log_abs_le _ hSc (by have := hB.hLogBound44; have := hB.gcd; linarith)
  have hSaHeightLe : integerLogHeight R.toRatSubalgebra ≤ finrank ℚ F * onePlusLogAbsDiscriminant F := integer_log_height_le_of_log_abs_le _ hsa hB.aBalance.1
  have lsb : integerLogHeight R.hbStep ≤ finrank ℚ F * onePlusLogAbsDiscriminant F := integer_log_height_le_of_log_abs_le _ hSb hB.cBalance2.1
  have hNaHeightLe : integerLogHeight R.hInPolar ≤ (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F := integer_log_height_le_of_log_abs_le _ hna hB.toRatSubalgebra.1
  have hNbHeightLe : integerLogHeight R.nb ≤ (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F := integer_log_height_le_of_log_abs_le _ hnb hB.hbStep.1
  have hNcHeightLe : integerLogHeight R.hNormHeight2 ≤ (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F := integer_log_height_le_of_log_abs_le _ hnc hB.sc.1
  have hMOneHeightBound : integerLogHeight R.M₁ ≤ integerLogHeight (R.toRatSubalgebra ^ r) + integerLogHeight (R.hbStep ^ r) + integerLogHeight R.hInPolar + integerLogHeight R.nb + integerLogHeight R.hNormHeight2 :=
    integer_log_height_mul_five_le _ _ _ _ _
  have hMuHeightLeSum : integerLogHeight R.μ ≤ integerLogHeight R.M₀ + integerLogHeight R.M₁ := logHeight_mul_le2 _ _
  have hHeightSaPow := integer_log_height_pow_le3 R.toRatSubalgebra r
  have hSbPowHeight := integer_log_height_pow_le3 R.hbStep r
  have hRMulSaHeightLe : (r : ℝ) * integerLogHeight R.toRatSubalgebra ≤ r * (finrank ℚ F * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left hSaHeightLe (by positivity)
  have hRMulSbHeightLe : (r : ℝ) * integerLogHeight R.hbStep ≤ r * (finrank ℚ F * onePlusLogAbsDiscriminant F) := mul_le_mul_of_nonneg_left lsb (by positivity)
  have lia : integerLogHeight (R.μ * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2) ≤
      integerLogHeight R.μ + integerLogHeight (R.hbStep ^ r) + integerLogHeight R.hInPolar + integerLogHeight R.nb + integerLogHeight R.hNormHeight2 := integer_log_height_mul_five_le _ _ _ _ _
  have lib : integerLogHeight (R.μ * R.toRatSubalgebra ^ r * R.hInPolar * R.nb * R.hNormHeight2) ≤
      integerLogHeight R.μ + integerLogHeight (R.toRatSubalgebra ^ r) + integerLogHeight R.hInPolar + integerLogHeight R.nb + integerLogHeight R.hNormHeight2 := integer_log_height_mul_five_le _ _ _ _ _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((finrank ℚ F : ℝ) + cubicDegreeBound2 (finrank ℚ F)) * onePlusLogAbsDiscriminant F +
      3 * r * finrank ℚ F * onePlusLogAbsDiscriminant F + 6 * (r : ℝ) ^ 4 * finrank ℚ F * onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
  have hSecondProductHeight : integerLogHeight (R.μ * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2) ≤ K := by rw [hK]; linarith
  have hFirstProductHeight : integerLogHeight (R.μ * R.toRatSubalgebra ^ r * R.hInPolar * R.nb * R.hNormHeight2) ≤ K := by rw [hK]; linarith
  have ha0 : logHouse (auxVarValues R AuxVar2.prodA) ≤ integerLogHeight (R.μ * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2) + logHouse (R.a * R.ζ ^ r) := by
    have := Lmul ((R.μ * R.hbStep ^ r * R.hInPolar * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) (R.a * R.ζ ^ r)
    rw [Lint] at this; rw [hAssignProdA]; exact this
  have hProdBLogHouseLe : logHouse (auxVarValues R AuxVar2.base_specialization) ≤
      integerLogHeight (R.μ * R.toRatSubalgebra ^ r * R.hInPolar * R.nb * R.hNormHeight2) + logHouse ((R.c - R.a) * R.ξ ^ r) := by
    have := Lmul ((R.μ * R.toRatSubalgebra ^ r * R.hInPolar * R.nb * R.hNormHeight2 : ℤ) : 𝓞 F) ((R.c - R.a) * R.ξ ^ r)
    rw [Lint] at this; rw [hAssignProdB]; exact this
  have n746359 : (finrank ℚ F : ℝ) * logHouse (R.a * R.ζ ^ r) ≤ logNorm2 R.a + finrank ℚ F * (r * onePlusLogAbsDiscriminant F) := by
    have := mul_le_mul_of_nonneg_left hB.aBalance.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm2 R.a / finrank ℚ F) = logNorm2 R.a := by field_simp
    rw [mul_add, e] at this; exact this
  have hRankMulBLogHouseLe : (finrank ℚ F : ℝ) * logHouse ((R.c - R.a) * R.ξ ^ r) ≤
      logNorm2 (R.c - R.a) + finrank ℚ F * (r * onePlusLogAbsDiscriminant F) := by
    have := mul_le_mul_of_nonneg_left hB.cBalance2.2.1 hD.le
    have e : (finrank ℚ F : ℝ) * (logNorm2 (R.c - R.a) / finrank ℚ F) = logNorm2 (R.c - R.a) := by field_simp
    rw [mul_add, e] at this; exact this
  have hScaledAZero := mul_le_mul_of_nonneg_left ha0 hD.le
  have hScaledBaseCoord := mul_le_mul_of_nonneg_left hProdBLogHouseLe hD.le
  have hScaledSecondHeight := mul_le_mul_of_nonneg_left hSecondProductHeight hD.le
  have hScaledFirstHeight := mul_le_mul_of_nonneg_left hFirstProductHeight hD.le
  have hALogNormBounds := hLogNormBounds R.a hB.ha
  have hBLogNormBounds := hLogNormBounds (R.c - R.a) hB.hb
  have hCLogNormBounds := hLogNormBounds R.c R.hc
  have hANorm2 : logNorm2 R.a ≤ finrank ℚ F * (StatementData.ht X + onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1)) := by
    have := mul_le_mul_of_nonneg_left hB.hDistLe6 hD.le; linarith [hALogNormBounds.2]
  have ub : logNorm2 (R.c - R.a) ≤ finrank ℚ F * (StatementData.ht X + onePlusLogAbsDiscriminant F + (3 * finrank ℚ F + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hB.scaleK hD.le; linarith [hBLogNormBounds.2]
  have hCNorm2 : logNorm2 R.c ≤ finrank ℚ F * (StatementData.ht X + onePlusLogAbsDiscriminant F) := by
    have := mul_le_mul_of_nonneg_left hB.quarterMin hD.le; linarith [hCLogNormBounds.2]
  have ta := mul_le_mul_of_nonneg_left hANorm2 hInvRNonneg
  have tb := mul_le_mul_of_nonneg_left ub hInvRNonneg
  have hInvRMulBound := mul_le_mul_of_nonneg_left hCNorm2 hInvRNonneg
  have hU : (∏ j, R.hANorm2 j ^ ex r j) ≠ 0 := by
    intro h0
    have hARelation : (R.hInPolar : 𝓞 F) * R.a = (∏ j, R.hANorm2 j ^ ex r j) * R.a₂ := R.hARelation
    rw [h0, zero_mul] at hARelation
    exact mul_ne_zero (Int.cast_ne_zero.mpr hna) hB.ha hARelation
  have hV : (∏ j, R.ub j ^ ex r j) ≠ 0 := by
    intro h0
    have hIdentity5 : (R.nb : 𝓞 F) * (R.c - R.a) = (∏ j, R.ub j ^ ex r j) * R.b₂ := R.hIdentity5
    rw [h0, zero_mul] at hIdentity5
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnb) hB.hb hIdentity5
  have hW : (∏ j, R.hCNorm2 j ^ ex r j) ≠ 0 := by
    intro h0
    have hCRelation : (R.hNormHeight2 : 𝓞 F) * R.c = (∏ j, R.hCNorm2 j ^ ex r j) * R.c₂ := R.hCRelation
    rw [h0, zero_mul] at hCRelation
    exact mul_ne_zero (Int.cast_ne_zero.mpr hnc) R.hc hCRelation
  have hga := prod_pow_ex_sub_one_ne_zero hU
  have hgb := prod_pow_ex_sub_one_ne_zero hV
  have hWLogNorm := prod_pow_ex_sub_one_ne_zero hW
  have hLogNormPhi : logNorm2 R.φ = logNorm2 (∏ j, R.hANorm2 j ^ (ex r j - 1)) + logNorm2 (∏ j, R.ub j ^ (ex r j - 1)) +
      logNorm2 (∏ j, R.hCNorm2 j ^ (ex r j - 1)) := by
    show logNorm2 ((∏ j, R.hANorm2 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
      (∏ j, R.hCNorm2 j ^ (ex r j - 1))) = _
    rw [hLogNormMul _ _ (mul_ne_zero hga hgb) hWLogNorm, hLogNormMul _ _ hga hgb]
  have hNaAux := hB.toRatSubalgebra.2.2
  have hNbAux := hB.hbStep.2.2
  have hNcAux := hB.sc.2.2
  rw [e2] at hNaAux hNbAux hNcAux
  have radius2 := hB.radius2
  have hNormHeight2 := hB.hNormHeight2
  have hRankMulDeltaLe := mul_le_mul_of_nonneg_left hδ hD.le
  obtain ⟨heightThreshold, hHeightThresholdEq⟩ : ∃ heightThreshold : ℝ, heightThreshold = 2 * K + 2 * r * onePlusLogAbsDiscriminant F + 10 * finrank ℚ F + 6 +
      (r : ℝ)⁻¹ * (6 * onePlusLogAbsDiscriminant F + 12 * finrank ℚ F + 6) + 3 * onePlusLogAbsDiscriminant F := ⟨_, rfl⟩
  have main : (finrank ℚ F : ℝ) * (logHouse (auxVarValues R AuxVar2.prodA) + logHouse (auxVarValues R AuxVar2.base_specialization)) +
      finrank ℚ F * (δ * StatementData.ht X) - 6 * (r : ℝ)⁻¹ * (finrank ℚ F * StatementData.ht X) -
      finrank ℚ F * heightThreshold ≤ logNorm2 R.φ := by
    rw [hHeightThresholdEq]; linarith
  have tX : (r : ℝ)⁻¹ * (6 * onePlusLogAbsDiscriminant F + 12 * finrank ℚ F + 6) ≤ 1 / 2 * (6 * onePlusLogAbsDiscriminant F + 12 * finrank ℚ F + 6) :=
    mul_le_mul_of_nonneg_right hInvRLeHalf (by positivity)
  have hLinearRankLeMulLD : 16 * (finrank ℚ F : ℝ) + 9 ≤ (16 * finrank ℚ F + 9) * onePlusLogAbsDiscriminant F :=
    le_mul_of_one_le_right (by positivity) hOneLeLD
  have hFourthMulRankNonneg : (0 : ℝ) ≤ (r : ℝ) ^ 4 * finrank ℚ F := by positivity
  have hBezoutSumBound : 2 * (cubicDegreeBound2 (finrank ℚ F) : ℝ) + 18 * finrank ℚ F + 6 * r * finrank ℚ F +
      12 * (r : ℝ) ^ 4 * finrank ℚ F + 2 * r + 15 ≤ auxParamThreshold (finrank ℚ F) r := by
    rw [hcF]; linarith
  have hMulRightBound := mul_le_mul_of_nonneg_right hBezoutSumBound hLDNonneg
  have hHeightFactorBound : heightThreshold ≤ (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F := by
    rw [hHeightThresholdEq, hK]; linarith
  have hScaledHeightFactor := mul_le_mul_of_nonneg_left hHeightFactorBound hD.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [zc]; exact mul_ne_zero (mul_ne_zero hMuCastNeZero hCastMOneNeZero) R.hc
  · rw [hAssignMEqMuSq]; exact pow_ne_zero _ hMuCastNeZero
  ·
    have h1 : logNorm2 (auxVarValues R AuxVar2.c) ≤ integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.c)) := log_abs_le_integer_log_height2 _
    rw [zc, hLogNormMul _ _ (mul_ne_zero hMuCastNeZero hCastMOneNeZero) R.hc] at h1
    have h2 := (hLogNormBounds _ (mul_ne_zero hMuCastNeZero hCastMOneNeZero)).1
    have h3 : 3 * (finrank ℚ F : ℝ) + 1 ≤ (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F := by
      have : 3 * (finrank ℚ F : ℝ) + 1 ≤ (auxParamThreshold (finrank ℚ F) r : ℝ) := by
        rw [hcF]; linarith
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hD.le
    rw [zc]; linarith
  ·
    have h1 : logNorm2 R.φ ≤ integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.energy)) := by rw [hEnergyEqPhi]; exact log_abs_le_integer_log_height2 _
    rw [hSixDivR]; linarith
  ·
    have h1 : integerLogHeight (Algebra.norm ℤ (auxVarValues R AuxVar2.energy)) ≤ finrank ℚ F * logHouse R.φ := by
      rw [hEnergyEqPhi]; exact integer_log_height_norm_le _
    have h2 : logHouse R.φ ≤ logHouse (∏ j, R.hANorm2 j ^ (ex r j - 1)) + logHouse (∏ j, R.ub j ^ (ex r j - 1)) +
        logHouse (∏ j, R.hCNorm2 j ^ (ex r j - 1)) := by
      have := Lmul ((∏ j, R.hANorm2 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)))
        (∏ j, R.hCNorm2 j ^ (ex r j - 1))
      have := Lmul (∏ j, R.hANorm2 j ^ (ex r j - 1)) (∏ j, R.ub j ^ (ex r j - 1))
      show logHouse ((∏ j, R.hANorm2 j ^ (ex r j - 1)) * (∏ j, R.ub j ^ (ex r j - 1)) *
        (∏ j, R.hCNorm2 j ^ (ex r j - 1))) ≤ _
      linarith
    have hUaProdLogHouseLe : logHouse (∏ j, R.hANorm2 j ^ (ex r j - 1)) ≤ logHouse R.a + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F :=
      hB.toRatSubalgebra.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hUbProdLogHouseLe : logHouse (∏ j, R.ub j ^ (ex r j - 1)) ≤ logHouse (R.c - R.a) + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F :=
      hB.hbStep.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hUcProdLogHouseLe : logHouse (∏ j, R.hCNorm2 j ^ (ex r j - 1)) ≤ logHouse R.c + (r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F :=
      hB.sc.2.1 (fun j => ex r j - 1) (fun j => Nat.sub_le _ _)
    have hHeightFactorEq : (auxParamThreshold (finrank ℚ F) r : ℝ) * onePlusLogAbsDiscriminant F =
        100 * ((cubicDegreeBound2 (finrank ℚ F) : ℝ) * onePlusLogAbsDiscriminant F) + 100 * ((finrank ℚ F : ℝ) * ((r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F)) +
        100 * ((r : ℝ) ^ 4 * onePlusLogAbsDiscriminant F) := by rw [hcF]; ring
    have hLE : onePlusLogAbsDiscriminant F ≤ (cubicDegreeBound2 (finrank ℚ F) : ℝ) * onePlusLogAbsDiscriminant F := le_mul_of_one_le_left hLDNonneg hOneLeBezout
    have Q : logHouse (∏ j, R.hANorm2 j ^ (ex r j - 1)) + logHouse (∏ j, R.ub j ^ (ex r j - 1)) +
        logHouse (∏ j, R.hCNorm2 j ^ (ex r j - 1)) ≤ 10 * StatementData.ht X := by
      have := hB.hDistLe6; have := hB.scaleK; have := hB.quarterMin
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h2.trans Q) hD.le
    linarith

end ArithmeticCore.F
