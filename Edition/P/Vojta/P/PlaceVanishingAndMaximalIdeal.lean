/- Reading edition
Relates vanishing order at least one at a place of a complex curve function field to
membership in the maximal ideal, and shows bivariate polynomials in vanishing functions
keep their constant term.
-/

import P.Vojta.P.PlaneCurveRelationDegrees
noncomputable section
namespace ArithmeticCore.Vojta.PlaneCurveDerivatives
open MvPolynomial ValuedFunctionFields IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem ge_zero_of_ge_one (P : Place5 ℂ K) {a : K} (h : P.OrderAtLeast3 1 a) : P.OrderAtLeast3 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem algebraMap_ge_zero (hC : FunctionFieldInputs) [IsCurveFunctionField ℂ K] (P : Place5 ℂ K) (c : ℂ) :
    P.OrderAtLeast3 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.valZero ℂ K P c hc]

theorem aeval_sub_constantCoeff_ge_one (hC : FunctionFieldInputs) [IsCurveFunctionField ℂ K] (P : Place5 ℂ K) {u v : K} (hu : P.OrderAtLeast3 1 u)
    (hWitness : P.OrderAtLeast3 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.OrderAtLeast3 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.dualSpan ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.OrderAtLeast3 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.OrderAtLeast3 0 (aeval ![u, v] p) := by
      have := hC.dualSpan ℂ K P 0 _ _ (ge_zero_of_ge_one P hp) (algebraMap_ge_zero hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.existence3 ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem mem_maximalIdeal_of_order_pos (P : Place5 ℂ K) {b : K} (hb : 1 ≤ P.order3 b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold Place5.order3 at hb
  split_ifs at hb with hbAux2
  · refine ⟨hbAux2, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have hNonzero : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have hBounded3 : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem hNonzero hBounded3
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem algebraMap_not_mem_maximalIdeal (P : Place5 ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.algebraMapMem c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.algebraMapMem _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem ge_one_of_mem_maximalIdeal (hC : FunctionFieldInputs) [IsCurveFunctionField ℂ K] (P : Place5 ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.OrderAtLeast3 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.valMul ℂ K P w ((hC.hMemIff ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply algebraMap_not_mem_maximalIdeal P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, hSizeEq2⟩ := mem_maximalIdeal_of_order_pos P h1
    apply algebraMap_not_mem_maximalIdeal P hc
    have := (maximalIdeal P.R).sub_mem hm hSizeEq2
    convert this using 1
    ext; simp

theorem constant_coeff_zero_of_common_zero (hC : FunctionFieldInputs) [IsCurveFunctionField ℂ K] {u v : K} (P : Place5 ℂ K) (hu : P.OrderAtLeast3 1 u)
    (hWitness : P.OrderAtLeast3 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (coordinateForm D y) = 0) : y (0, 0) = 0 := by
  have := aeval_sub_constantCoeff_ge_one hC P hu hWitness (coordinateForm D y)
  rw [h, constantCoeff_eq, coeff_box_polynomial] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.valZero ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end ArithmeticCore.Vojta.PlaneCurveDerivatives
