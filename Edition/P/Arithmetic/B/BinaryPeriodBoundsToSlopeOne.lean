/- Reading edition
Combines cardinality estimates, the Taylor jet height threshold and the period cover to
deduce slope one abc inequalities from binary period bounds.
-/

import P.Arithmetic.S.SlopeOnePeriodConstructionStatements
import P.NumberFields.N.NumberFieldHeightRecursionProperties
import P.NumberFields.B.BinaryCubicRadicalComparison

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory NumberField Module ArithmeticCore.NumberFields ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence

namespace SlopeOneReduction

theorem card_relation_index (r : ℕ) : Fintype.card (RelationIndex3 r) = 3 * (r ^ 2 + 1) := by
  simp [RelationIndex3, Fintype.card_prod, Fintype.card_option]

theorem card_constraint (r : ℕ) : Fintype.card (Constraint r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [Constraint, RelationIndex3, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem exponent_r_succ_eq (t : ℕ) : clippedFloor (t + 1) = 18 * (t + 2) := by
  unfold clippedFloor exponentR2
  ring

theorem order_le_depth_scaled_weight (t : ℕ) :
    order t ≤ depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) := by
  have hs : 0 < rootAuxiliaryOffset 3 := by norm_num [rootAuxiliaryOffset, matrixAuxiliaryOffset, firstPowerExponent, secondPowerExponent]
  have h : 1 ≤ auxiliaryDegreeAllowance (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) := by
    unfold auxiliaryDegreeAllowance HeightElimination.baseMultiplicity
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order depthScaledWeightBound
  exact Nat.le_mul_of_pos_right _ h

theorem count_le_degree (t : ℕ) : count2 t ≤ certificateWeightBound t := by
  have h1 := order_le_depth_scaled_weight t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ clippedFloor t := by simp only [clippedFloor, exponentR2]; omega
  have hq : 1 ≤ clippedFloor t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) := le_trans h0 h1
  have k1_2 := Nat.mul_le_mul_left (clippedFloor t ^ 2) he
  have k2 := Nat.mul_le_mul_right (depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t))) hq
  unfold count2 certificateWeightBound
  apply max_le <;> nlinarith

theorem card_constraint_le_count (t : ℕ) : Fintype.card (Constraint (clippedFloor (t + 1))) ≤ count2 (t + 1) := by
  rw [card_constraint, exponent_r_succ_eq]
  unfold count2
  refine le_trans ?_ (le_max_left _ _)
  rw [exponent_r_succ_eq]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_relation_index_le_count (t : ℕ) : Fintype.card (RelationIndex3 (clippedFloor (t + 1))) ≤ count2 (t + 1) := by
  rw [card_relation_index, exponent_r_succ_eq]
  unfold count2
  refine le_trans ?_ (le_max_left _ _)
  rw [exponent_r_succ_eq]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_relation_index_mul_le_count (t : ℕ) :
    Fintype.card (RelationIndex3 (clippedFloor (t + 1))) * (Fintype.card Unit + 1) ≤ count2 (t + 1) := by
  rw [card_relation_index, Fintype.card_unit, exponent_r_succ_eq]
  unfold count2
  refine le_trans ?_ (le_max_left _ _)
  rw [exponent_r_succ_eq]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem jet_threshold_eq_discriminant_term (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (ratio_const_of_sq_eq (t + 1) : ℝ) * taylorJetHeightBound (order (t + 1)) F =
      (discriminantCoefficient t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F) := by
  simp only [taylorJetHeightBound, discriminantCoefficient]
  push_cast
  ring

theorem radical_le_of_slope_bound (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end SlopeOneReduction

open SlopeOneReduction in
theorem slope_one_reduction : SlopeOneReduction := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have hLDef : Real.log |(discr F : ℝ)| / finrank ℚ F = logRootDiscriminant F := rfl
  rw [hLDef] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := logRootDiscriminant F
  set D : ℝ := (discriminantCoefficient t : ℝ)
  set K : ℝ := (C t (certificateWeightBound (t + 1)) : ℝ)
  have hN := logarithmic_radical_nonneg x
  have hL : 0 ≤ L := log_root_discriminant_nonneg F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have hXZero : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * StatementData.logarithmicRadical2 x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans hXZero hX)
  have hRadicalLe2 : StatementData.logarithmicRadical2 x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * StatementData.ht x := by
    push_cast
    exact radical_le_of_slope_bound _ _ _ hu (by nlinarith)
  have hsize : (ratio_const_of_sq_eq (t + 1) : ℝ) * taylorJetHeightBound (order (t + 1)) F ≤ StatementData.ht x := by
    rw [jet_threshold_eq_discriminant_term]
    nlinarith
  obtain ⟨c, hNormLtDiv, hSAux, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize hRadicalLe2
  have hθ := hC t F (Constraint (clippedFloor (t + 1))) (RelationIndex3 (clippedFloor (t + 1))) (RelationIndex3 (clippedFloor (t + 1))) Unit (certificateWeightBound (t + 1)) c
    Sum.inl (card_constraint_le_count t) (card_relation_index_le_count t) (card_relation_index_mul_le_count t) (count_le_degree (t + 1)) hSAux hgen
  nlinarith

end ArithmeticCore.Flat.One
