/- Reading edition
Combines height estimates for polynomial evaluation, powers, and finite sums to bound the
height of an evaluated polynomial quotient by an explicit multiple of J.
-/

import P.AdditionalResults.U.UniformNumberFieldAbcStatementsPart2
import P.AdditionalResults.T.ThreeModuleAggregator
import P.ExplicitBounds.E.EvaluationHeightsAndDehomogenization

noncomputable section
namespace ArithBounds.ProjectiveEstimates.PolynomialEstimates3.QuotientBounds
open ArithmeticCore AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField
    Module _root_.StatementData
  Height V V.Vojta
open Fintype (card)

section EffectiveMixedShimuraModelForm
variable {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}

private theorem ht_nonneg3 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_pow_le2 (x : F) (m : ℕ) : ht (x ^ m) ≤ m * ht x := by
  induction m with
  | zero => simp [StatementData.ht]
  | succ m ih =>
    rw [pow_succ]
    have := PeriodBounds.QuotientAndDeterminantSizeBounds.ht_mul_le (x ^ m) x
    push_cast
    linarith

private theorem ht_sum_le {ι : Type} (s : Finset ι) (y : ι → F) :
    ht (∑ i ∈ s, y i) ≤ ∑ i ∈ s, (Real.log 2 + ht (y i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PeriodBounds.QuotientAndDeterminantSizeBounds.ht_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := PeriodBounds.QuotientAndDeterminantSizeBounds.ht_add_le (y a) (∑ i ∈ s, y i)
    linarith

private theorem ht_eval_params_and_vars_le (hQ : ArithmeticCore.V.Vojta.QuotientHeightBound G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : Bounded2 g P) (c : γ → F) (x : ι → F) :
    ht (evalParamsAndVars c x P) ≤ G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) := by
  have h1 : Bounded2 g (1 : MvPolynomial (γ ⊕ ι) ℤ) := ⟨by simp, by simp [Nat.one_le_two_pow]⟩
  have h := hQ g F (γ ⊕ ι) (Sum.elim c x) (evalParamsAndVars c x P) ⟨P, 1, hP, h1, by simp, by
    rw [map_one, one_mul]; rfl⟩
  simpa [Fintype.sum_sum_type] using h

private theorem ht_eval_at_root_le (hQ : ArithmeticCore.V.Vojta.QuotientHeightBound G) {γ ι : Type} [Fintype γ]
    [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : UnivariateCoefficientBound g P) (c : γ → F) (x : ι → F)
    (ϑ : F) : ht (evalAtRoot c x ϑ P) ≤
      (g + 1) * (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
  unfold evalAtRoot
  rw [Polynomial.eval₂_eq_sum_range]
  refine (ht_sum_le _ _).trans ?_
  have hTheta13 := ht_nonneg3 ϑ
  have hS : 0 ≤ ∑ j, ht (c j) + ∑ l, ht (x l) :=
    add_nonneg (Finset.sum_nonneg fun j _ => ht_nonneg3 _)
        (Finset.sum_nonneg fun l _ => ht_nonneg3 _)
  have hLogBound28 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hX : 0 ≤ Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ := by
    positivity
  calc ∑ i ∈ Finset.range (P.natDegree + 1),
        (Real.log 2 + ht (evalParamsAndVars c x (P.coeff i) * ϑ ^ i))
      ≤ ∑ _i ∈ Finset.range (P.natDegree + 1),
          (Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h1 := PeriodBounds.QuotientAndDeterminantSizeBounds.ht_mul_le (evalParamsAndVars c x (P.coeff i)) (ϑ ^ i)
        have h2 := ht_eval_params_and_vars_le hQ (hP.2 i) c x
        have h3 := ht_pow_le2 ϑ i
        have hi' : (i : ℝ) ≤ g := by
          have := Finset.mem_range.1 hi
          have := hP.1
          exact_mod_cast (by omega : i ≤ g)
        have h4 : (i : ℝ) * ht ϑ ≤ g * ht ϑ := mul_le_mul_of_nonneg_right hi' hTheta13
        linarith
    _ = (P.natDegree + 1 : ℕ) * (Real.log 2 + G g *
        (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := hP.1
        push_cast
        exact_mod_cast (by omega : P.natDegree + 1 ≤ g + 1)

end EffectiveMixedShimuraModelForm

def evaluatedRatioHeightBound (G : ℕ → ℕ) (g : ℕ) : ℕ :=
  (g + 1) * (1 + G g * (1 + g + g * g) + g * g) + G g * (1 + g + g * g)

theorem ht_evaluated_ratio_le {F : Type} [Field F] [NumberField F] {G : ℕ → ℕ}
    (hQ : ArithmeticCore.V.Vojta.QuotientHeightBound G)
    {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ} {D : MvPolynomial (γ ⊕ ι) ℤ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hD : Bounded2 g D) (hP : UnivariateCoefficientBound g P)
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (c : γ → F) (x : ι → F) (ϑ : F) (J : ℝ) (hIndexJ : 1 ≤ J)
    (hc : ∀ j, ht (c j) ≤ J) (hx : ∀ l, ht (x l) ≤ g * J) (hTheta13 : ht ϑ ≤ g * J) :
    ht (evalAtRoot c x ϑ P / evalParamsAndVars c x D) ≤ evaluatedRatioHeightBound G g * J := by
  have hJNonneg : 0 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hγ' : (card γ : ℝ) ≤ g := by exact_mod_cast hγ
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hSc : ∑ j, ht (c j) ≤ g * J := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, J := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * J := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * J := mul_le_mul_of_nonneg_right hγ' hJNonneg
  have hSumHt : ∑ l, ht (x l) ≤ g * (g * J) := by
    calc ∑ l, ht (x l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hx l
      _ = card ι * (g * J) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * (g * J) := mul_le_mul_of_nonneg_right hι' (by positivity)
  have hA : 1 + (∑ j, ht (c j) + ∑ l, ht (x l)) ≤ (1 + g + g * g) * J := by nlinarith
  have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hMulLe := mul_le_mul_of_nonneg_left hA hGNonneg
  have hD' := ht_eval_params_and_vars_le hQ hD c x
  have hR := ht_eval_at_root_le hQ hP c x ϑ
  have hLogBound28 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hGHtLe : (g : ℝ) * ht ϑ ≤ g * (g * J) := mul_le_mul_of_nonneg_left hTheta13 hg0
  have hTotalLe : Real.log 2 + G g * (1 + (∑ j, ht (c j) + ∑ l, ht (x l))) + g * ht ϑ ≤
      (1 + G g * (1 + g + g * g) + g * g) * J := by nlinarith
  have hR' :
      ht (evalAtRoot c x ϑ P) ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) :=
    hR.trans (mul_le_mul_of_nonneg_left hTotalLe (by positivity))
  calc ht (evalAtRoot c x ϑ P / evalParamsAndVars c x D)
        ≤ ht (evalAtRoot c x ϑ P) + ht (evalParamsAndVars c x D) :=
        PeriodBounds.QuotientAndDeterminantSizeBounds.ht_div_le _ _
    _ ≤ (g + 1) * ((1 + G g * (1 + g + g * g) + g * g) * J) + G g * ((1 + g + g * g) * J) :=
        add_le_add hR' (hD'.trans hMulLe)
    _ = evaluatedRatioHeightBound G g * J := by unfold evaluatedRatioHeightBound; push_cast; ring

end ArithBounds.ProjectiveEstimates.PolynomialEstimates3.QuotientBounds
