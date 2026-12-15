/- Reading edition
Combines a vanishing power sum estimate, an integer polynomial evaluation height bound and
auxiliary hypotheses to establish the stated recurrence bound.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem rec_bound_of_power_sum_estimates {A : ℕ → ℕ → ℕ → ℕ} {c1_2 : ℕ → ℕ} (hRadius : VanishingSumRatioHeightBound A) (hSetAux : NonTorsionHeightLowerBound c1_2)
    (hDetermined2 : IntegerEvalHeightBound) (hCAux7 : CoordinateFormHeightBound) (hAStep : LogarithmicInequalityBound) (hB : FormHeightAndSupNormLowerBounds) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant A c1_2) := by
  intro n e d K _ _ hd α P hnd hPDeg k hsum hsome
  obtain ⟨hα0, hRoot⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hBound⟩ := hRadius K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have hRatioNe : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hHeightBound := hSetAux K d hd (α i / α j) hRatioNe (hRoot i j hij)
  have hAbsKNonneg : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have hAbsKLe : |(k : ℝ)| ≤ (c1_2 d : ℝ) * (|(k : ℝ)| * formHeight2 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hHeightBound hAbsKNonneg
    linarith
  obtain ⟨hA, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set logK : ℝ := Real.log (|(k : ℝ)| + 1) with hLProdLower
  have hLogKNonneg : 0 ≤ logK := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogELe : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have hHeightSumLe : ∀ l, formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l] ≤
      formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * logK + e := by
    intro l
    have h1 := hDetermined2 K e (P l) (hPDeg l) k
    have h2 := hCAux7 K n α l
    linarith
  have hSumHeightLe : ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
      exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e := by
    calc ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l])
        ≤ ∑ l : Fin n, (formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * logK + e) :=
          Finset.sum_le_sum fun l _ => hHeightSumLe l
      _ = (∑ l : Fin n, formHeight2 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight2 α + e * logK + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e := by simp only [exponentialPolynomialHeight]; nlinarith
  set X : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| with hX
  have hTotalHeightNonneg : 0 ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; exact add_nonneg hA (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with hcBound3
  have hC2Nonneg : 0 ≤ c2 := by positivity
  set am : ℝ := (maxConstantUpTo A n d : ℝ) with ham
  have hamNonneg : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with hOneLe2
  set c2NE : ℝ := c2 * n * e with hCTwoLe
  have hCoeffNonneg : 0 ≤ c2NE := by positivity
  have hFormHeightLe : formHeight2 α ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight2 ![α i / α j] ≤ C1 * X + c2NE * logK := by
    refine hBound.trans ?_
    have h1 : c2 * ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e) := mul_le_mul_of_nonneg_left hSumHeightLe hC2Nonneg
    have h2 : (n : ℝ) * formHeight2 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) hNNonneg
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : exponentialPolynomialHeight e α P + n * formHeight2 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 hC2Nonneg
    have hAmLe : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) hamNonneg
    have e1 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e) =
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) + c2 * n * e * logK := by ring
    have e2 : C1 * X + c2NE * logK = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * logK := by
      rw [hOneLe2, hCTwoLe]; ring
    rw [e2]
    linarith
  have hThirdNonneg : (0 : ℝ) ≤ c1_2 d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (c1_2 d : ℝ) * C1 * X + ((c1_2 d : ℝ) * c2NE) * logK := by
    have := mul_le_mul_of_nonneg_left hbound hThirdNonneg
    have hDistrib : (c1_2 d : ℝ) * (C1 * X + c2NE * logK) = (c1_2 d : ℝ) * C1 * X + ((c1_2 d : ℝ) * c2NE) * logK := by ring
    linarith
  have habs := hAStep |(k : ℝ)| ((c1_2 d : ℝ) * C1 * X) ((c1_2 d : ℝ) * c2NE) hAbsKNonneg (by positivity) hfin
  have hcast : (exponentialZeroBoundConstant A c1_2 n e d : ℝ) = 2 * (c1_2 d : ℝ) * C1 + ((c1_2 d : ℝ) * c2NE) ^ 2 := by
    simp only [exponentialZeroBoundConstant, hOneLe2, hCTwoLe, hcBound3, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((c1_2 d : ℝ) * c2NE) ^ 2 ≤ ((c1_2 d : ℝ) * c2NE) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have hCoeffEq : (2 * (c1_2 d : ℝ) * C1 + ((c1_2 d : ℝ) * c2NE) ^ 2) * X =
      2 * ((c1_2 d : ℝ) * C1 * X) + ((c1_2 d : ℝ) * c2NE) ^ 2 * X := by ring
  rw [hCoeffEq]
  linarith

end ArithmeticCore.Roth2.Subspace2
