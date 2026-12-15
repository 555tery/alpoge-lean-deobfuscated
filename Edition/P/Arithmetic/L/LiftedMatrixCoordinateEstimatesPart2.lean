/- Reading edition
Combines quotient and counting estimates with a growth lift, using a quadratic parameter
enlargement to control the resulting coordinate bound.
-/

module
public import P.Arithmetic.L.LiftedTangentSystemBound
public import P.Vojta.D.DehomogenizedTangentAndHeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V.CenteredGaussianCombinations ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs System
open Fintype (card)

namespace SystemHeightBound

open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.NormalizedSystemHeightBound

theorem quadratic_shift_le_growth {G : ℕ → ℕ} (hG : Good G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((four_mul_succ_sq_le_add_two_pow_self (n + d)).trans (hG.2 (n + d)))

theorem double_growth_quadratic_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (quadratic_shift_le_growth hG.1 n d))).trans (growth_triple_le_lift2 hG _)

theorem scaled_reciprocal_le_of_quadratic {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end SystemHeightBound

open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.NormalizedSystemHeightBound SystemHeightBound in
theorem coordinate_estimate_of_lift : LiftedBoundFromTangentSystems := by
  intro euler G G' hG quot slot_optional_label_card_le of_le_const_level S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have hCardLeN : card (S.GridBoundary lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ include_boundary_variables_injective).trans hn
  have hsize : card (S.GridBoundary lead ⊕ S.ν) + card (ShiftedRatioIndex S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (ShiftedRatioIndex S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ShiftedRatioIndex, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have hSliceIff : ∀ i, Bounded2 (4 * (n + 1) ^ 2 + d) (normalizedRelations2 lead i) := fun i => by
    have h0 := bounded_of_small_of_card_le (hρ i) hn
    have h1 := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (normalizedVariable lead) h0
      (bounded_dehomogenized_variable lead)
    exact bounded_mono116 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2 + d) (shiftedRatioNumerator lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2 + d) (shiftedRatioDenominator2 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ) := bounded_const_of_nat_abs_le_two (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      exact ⟨bounded_mono116 hc (by omega), bounded_mono116 (bounded_const_of_nat_abs_le_two (c := 1) (by norm_num)) (by omega)⟩
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      have hm := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (bounded_dehomogenized_variable lead k.2.1)
      have ha := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (bounded_dehomogenized_variable lead k.1) hm
      exact ⟨bounded_mono116 ha (by omega), bounded_mono116 (bounded_dehomogenized_variable lead k.2.1) (by omega)⟩
  have hdeg : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := slot_optional_label_card_le S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.GridBoundary lead) S.ν (ShiftedRatioIndex S) (normalizedRelations2 lead) (shiftedRatioNumerator lead x)
      (shiftedRatioDenominator2 lead x) hsize hSliceIff hentry F hdeg (x ∘ includeBoundaryVariables lead) (fun s m => v s.1 (includeBoundaryVariables lead m))
      (shiftedRatio x) (shiftedRatioDerivative x v) (tangent_normalized_relations2 hyp hnx) (shifted_ratio_denominator_spec hnx) (shifted_ratio_derivative_identity hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (le_growth17 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := of_le_const_level S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (double_growth_quadratic_le_lift hG n d), fun α => (hs.2.2 α).trans (double_growth_quadratic_le_lift hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) ha hb
    have heq : ArithmeticCore.V.placeLogSum (tangentLogMinor (shiftedRatio x) (shiftedRatioDerivative x v)) (fun I s => shiftedRatio x (I s))
        (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) =
        ArithmeticCore.V.placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, blockLogHeight S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ includeBoundaryVariables lead) l) ≤ n * ∑ b, blockLogHeight S.β x b := by
      calc _ ≤ ∑ _l : S.GridBoundary lead ⊕ S.ν, ∑ b, blockLogHeight S.β x b :=
            Finset.sum_le_sum fun l _ => coord_height_le_sum_block_heights euler hl hyp hnx _
        _ = card (S.GridBoundary lead ⊕ S.ν) * ∑ b, blockLogHeight S.β x b := by simp
        _ ≤ n * ∑ b, blockLogHeight S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLeN) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have hRatioBound := scaled_reciprocal_le_of_quadratic (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast growth_four_mul_succ_sq_add_mul_le_lift hG hn d
    simp only [ArithmeticCore.V.MatrixHeightBoundExists.rhs]
    push_cast at hf hmono hRatioBound ⊢
    linarith

end ArithmeticCore.ExtendedVars.ExplicitInequalities2.MatrixHeightBoundExists
