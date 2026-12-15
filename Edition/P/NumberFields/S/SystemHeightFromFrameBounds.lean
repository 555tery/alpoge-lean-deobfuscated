/- Reading edition
Combines a geometric error estimate for growth functions with frame bounds to derive the
system height bound, comparing recursive height scales across lifted growth functions.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements
import P.Vojta.N.NormalizedChartsAndShiftedRatios

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open HeightFunctions NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.CenteredGaussianCombinations System
open ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.NormalizedSystemHeightBound
open Fintype (card)

namespace SystemHeightOfFrameBounds

theorem finrank_mul_height_recursion_le_lift (hT : heightRecursionProperties) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * parameterBound4 (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * parameterBound4 (G' n) F := by
  obtain ⟨-, hmono, hTSize, -, hmul⟩ := hT F
  have hNLeSq : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ parameterBound4 (G (4 * (n + 1) ^ 2)) F :=
    (hTSize _).trans (hmono _ _ (hG.1.1 hNLeSq))
  have h2 : ((2 : ℕ) : ℝ) * parameterBound4 (G (4 * (n + 1) ^ 2)) F ≤ parameterBound4 (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (add_self_and_mul_self_le_growth hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := growth_twice_four_mul_succ_sq_le_lift hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have hMulBound := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end SystemHeightOfFrameBounds

open SystemHeightOfFrameBounds in
theorem system_height_of_frame_bounds : SystemHeightOfFrameBounds := by
  intro hT euler G G' hG quot hQuotSpec hAuxHyp S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have hCardLeN : card (S.GridBoundary lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ include_boundary_variables_injective).trans hn
  have hsize : card (S.GridBoundary lead ⊕ S.ν) + card (ShiftedRatioIndex S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (ShiftedRatioIndex S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ShiftedRatioIndex, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have hLeadProp : ∀ i, Bounded2 (4 * (n + 1) ^ 2) (normalizedRelations2 lead i) := fun i => by
    have h0 := bounded_of_small_of_card_le (hρ i) hn
    have h1 := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (normalizedVariable lead) h0
      (bounded_dehomogenized_variable lead)
    exact bounded_mono116 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2) (shiftedRatioNumerator lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2) (shiftedRatioDenominator2 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.GridBoundary lead ⊕ S.ν) ℤ) := bounded_const_of_nat_abs_le_two (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      exact ⟨bounded_mono116 hc (by omega), bounded_mono116 (bounded_const_of_nat_abs_le_two (c := 1) (by norm_num)) (by omega)⟩
    · simp only [shiftedRatioNumerator, shiftedRatioDenominator2, h, ↓reduceIte]
      have hm := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (bounded_dehomogenized_variable lead k.2.1)
      have ha := (ArithmeticCore.UniformSelection.PolyNorms.small_poly_closure _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (bounded_dehomogenized_variable lead k.1) hm
      exact ⟨bounded_mono116 ha (by omega), bounded_mono116 (bounded_dehomogenized_variable lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hQuotSpec S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.GridBoundary lead) S.ν (ShiftedRatioIndex S) (normalizedRelations2 lead) (shiftedRatioNumerator lead x) (shiftedRatioDenominator2 lead x)
      hsize hLeadProp hentry F (x ∘ includeBoundaryVariables lead) (fun s m => v s.1 (includeBoundaryVariables lead m)) (shiftedRatio x) (shiftedRatioDerivative x v)
      (tangent_normalized_relations2 hyp hnx) (shifted_ratio_denominator_spec hnx) (shifted_ratio_derivative_identity hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (le_growth17 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := hAuxHyp S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (growth_twice_four_mul_succ_sq_le_lift hG n), fun α => (hs.2.2 α).trans (growth_twice_four_mul_succ_sq_le_lift hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) ha hb
    have heq : placeLogSum (tangentLogMinor (shiftedRatio x) (shiftedRatioDerivative x v)) (fun I s => shiftedRatio x (I s))
        (fun w => frameRatioIndex lead (a w)) (fun w => frameRatioIndex lead (b w)) =
        placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b :=
      rfl
    rw [heq] at hf
    have hSumNonneg : 0 ≤ ∑ b, blockLogHeight S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ includeBoundaryVariables lead) l) ≤ n * ∑ b, blockLogHeight S.β x b := by
      calc _ ≤ ∑ _l : S.GridBoundary lead ⊕ S.ν, ∑ b, blockLogHeight S.β x b :=
            Finset.sum_le_sum fun l _ => coord_height_le_sum_block_heights euler hl hyp hnx _
        _ = card (S.GridBoundary lead ⊕ S.ν) * ∑ b, blockLogHeight S.β x b := by simp
        _ ≤ n * ∑ b, blockLogHeight S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast hCardLeN) hSumNonneg
    have hScaledSumLe : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, blockLogHeight S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, blockLogHeight S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have hSystemSpec := finrank_mul_height_recursion_le_lift hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
