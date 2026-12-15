/- Reading edition
Bounds the projective exponent and additive constant to obtain the explicit slope one abc
family and transfer it to the all degrees formulation.
-/

import P.Arithmetic.E.ExplicitAbcGrowthStatements
import P.Arithmetic.P.ProjectiveGrowthBoundTransfer
import P.Arithmetic.S.SlopeOneAbcInputAssembly
import P.NumberFields.D.DoubleTowerAbcInequality

namespace ArithmeticCore.Flat.One
open E.TowerArith ArithmeticCore.NumberFields.ExplicitAbc Gadget Gadget.LocalCertificateExistence
open HasUniformCoordinateApproximation (below_absorb_offset)
open TowerConstants2 (imported_below_pow_of_le_two_pow)

def slopeOneAdditiveConstant (t : ℕ) : ℕ :=
  constantFromBound (projectiveBound (order (t + 1)) (7 * count2 (t + 1))) (certificateWeightBound (t + 1)) + discriminantCoefficient t

theorem slope_one_parameter_bounds (coeff : DiscriminantCoefficientBound) {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    projectiveExponent (order (t + 1)) ≤ 2 ^ (3 * l + 83) ∧ ImportedBelow 0 (36 * l + 754) 10 (slopeOneAdditiveConstant t) := by
  have hValueAtThree : rootAuxiliaryOffset 3 = 61 := rfl
  have el : auxiliaryLength 61 3 (t + 1) = l := by rw [auxiliaryLength, ← hl]; ring
  have hr₂ : 2 * exponentR2 3 (t + 1) ≤ l := by rw [exponentR2]; omega
  have hy : 20 ≤ l := by omega
  have D : ImportedBelow 0 (36 * l + 754) 0 (discriminantCoefficient t) :=
    tower_bound_of_le_two_pow ((coeff t).trans (Nat.pow_le_pow_right two_pos (show _ ≤ 36 * l + 754 by omega)))
  rw [slopeOneAdditiveConstant, constantFromBound, count2, certificateWeightBound, order, certificateLevel, clippedFloor, hValueAtThree, el]
  clear hl el
  generalize exponentR2 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @tower_bound_of_le_two_pow_twenty 0 l hy
  have n₁ := @tower_bound_of_le_two_pow_twenty 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, ImportedBelow 0 l c x → c ≤ 60 → ImportedBelow 0 (2 * l + 60) 0 x := fun h hc => below_absorb_offset h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : ImportedBelow 0 l 0 l := tower_bound_of_le_two_pow Nat.lt_two_pow_self.le
  have R : ImportedBelow 0 l 0 r := L.of_le2 hr
  have m0 : 2 * certificateDepth 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [certificateDepth, firstPowerExponent, pow_succ]
    omega
  have M : ImportedBelow 0 l 11 (certificateDepth 3 l + 1) := (tower_bound_of_le_two_pow (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * certificateDepth 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : ImportedBelow 0 (2 * l + 60) 0 (certificateSizeBound 3 l) := below_absorb_offset (imported_below_pow_of_le_two_pow
    ((((n₀ 2).mul (T.mul (L.add (n₀ (matrixAuxiliaryOffset 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30) (by decide)) S)
    (by omega)
  have C : ImportedBelow 0 l 22 (depthScaledWeightBound 61 l (certificateDepth 3 l)) := (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : ImportedBelow 0 (2 * l + 60) 20 (degreeScale2 (20 * r ^ 2 * depthScaledWeightBound 61 l (certificateDepth 3 l) + certificateSizeBound 3 l)) :=
    ((n₁ 1000).mul (((up (((n₀ 20).mul (R.pow 2)).mul C) (by decide)).add κ).pow 4)).mono (by decide)
  have depth : certificateDepth 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : 7 * max (10 * r ^ 2) (certificateDepth 3 l + 1) ≤ 2 ^ (2 * (l + 9) + 6) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    refine (Nat.mul_le_mul (show 7 ≤ 2 ^ 3 by norm_num) (max_le (by rw [pow_add]; omega) depth)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have B := below_absorb_offset (projective_growth_imported_below (x := l + 9) (by omega) (Nat.succ_pos _) depth shape
    ((below_absorb_offset Z (by omega)).mono (by decide))) (show _ ≤ 36 * l + 754 by omega)
  have n₂ := @tower_bound_of_le_two_pow_twenty 0 (36 * l + 754) (by omega)
  exact ⟨(cubic_bound_le_two_pow_of_le_two_pow (Nat.succ_pos _) depth).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((((n₂ 100).mul (below_absorb_offset Z (by omega))).mul (B.add (n₂ 1))).pow 2).add D).mono (by decide)⟩

theorem explicit_slope_one_of_growth_bounds (coeff : DiscriminantCoefficientBound)
    (h : sourceSlopeOneWith discriminantCoefficient slopeOneAdditiveConstant fun t => projectiveExponent (order (t + 1))) : sourceSlopeOneExplicit := by
  intro t F _ _ x h₀ h₁
  obtain ⟨e, c⟩ := slope_one_parameter_bounds coeff (t := t) rfl
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have additional_joint_input_proof : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F :=
    div_nonneg ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)
  have c' : slopeOneAdditiveConstant t ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := le_trans c (Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (show 36 * (1488 * (t + 2)) + 754 + 10 ≤ _ by omega)))
  exact (h t F x h₀ h₁).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (coeff t)) additional_joint_input_proof))
    (mul_le_mul (Nat.cast_le.2 c') (pow_le_pow_right₀ one (e.trans (Nat.pow_le_pow_right two_pos (by omega))))
      (pow_nonneg (zero_le_one.trans one) _) (Nat.cast_nonneg _)))

theorem all_degrees_of_explicit_slope_one (h : sourceSlopeOneExplicit) : NumberFields.Bounded2.InequalityFixedDegree2 := fun t F _ _ x h₀ h₁ => by
  have le : 2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (le_trans (by omega) Nat.lt_two_pow_self.le)
  refine (h t F x h₀ h₁).trans ?_
  rw [mul_add, ← add_assoc]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) (div_nonneg
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm) (Nat.cast_nonneg _)))) le_rfl

end ArithmeticCore.Flat.One
