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
  intro n e d K _ _ hd α P hnd hdeg k hsum hsome
  obtain ⟨hα0, hRoot5⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hAux⟩ := hRadius K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have hqPos2 : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hLow4 := hSetAux K d hd (α i / α j) hqPos2 (hRoot5 i j hij)
  have hkReal : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have hCeil : |(k : ℝ)| ≤ (c1_2 d : ℝ) * (|(k : ℝ)| * formHeight2 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hLow4 hkReal
    linarith
  obtain ⟨hNonneg, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set shareChannel : ℝ := Real.log (|(k : ℝ)| + 1) with hLProdLower
  have hCoeffNonneg6 : 0 ≤ shareChannel := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogLeE : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have hPointwise : ∀ l, formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l] ≤
      formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * shareChannel + e := by
    intro l
    have h1 := hDetermined2 K e (P l) (hdeg l) k
    have h2 := hCAux7 K n α l
    linarith
  have hRangeBound4 : ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
      exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * shareChannel + n * e := by
    calc ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l])
        ≤ ∑ l : Fin n, (formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * shareChannel + e) :=
          Finset.sum_le_sum fun l _ => hPointwise l
      _ = (∑ l : Fin n, formHeight2 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight2 α + e * shareChannel + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * shareChannel + n * e := by simp only [exponentialPolynomialHeight]; nlinarith
  set X : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| with hX
  have hTotalHeightNonneg : 0 ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; exact add_nonneg hNonneg (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with hcBound3
  have hTwentyLeC : 0 ≤ c2 := by positivity
  set am : ℝ := (maxConstantUpTo A n d : ℝ) with ham
  have hamNonneg : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with hOneLe2
  set hTwoLeC : ℝ := c2 * n * e with hCTwoLe
  have hConstantNonneg3 : 0 ≤ hTwoLeC := by positivity
  have hFormHeightLe : formHeight2 α ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight2 ![α i / α j] ≤ C1 * X + hTwoLeC * shareChannel := by
    refine hAux.trans ?_
    have h1 : c2 * ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * shareChannel + n * e) := mul_le_mul_of_nonneg_left hRangeBound4 hTwentyLeC
    have h2 : (n : ℝ) * formHeight2 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) hnNonneg
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : exponentialPolynomialHeight e α P + n * formHeight2 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 hTwentyLeC
    have h6 : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) hamNonneg
    have e1 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * shareChannel + n * e) =
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) + c2 * n * e * shareChannel := by ring
    have e2 : C1 * X + hTwoLeC * shareChannel = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * shareChannel := by
      rw [hOneLe2, hCTwoLe]; ring
    rw [e2]
    linarith
  have hClosureAux2 : (0 : ℝ) ≤ c1_2 d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (c1_2 d : ℝ) * C1 * X + ((c1_2 d : ℝ) * hTwoLeC) * shareChannel := by
    have := mul_le_mul_of_nonneg_left hbound hClosureAux2
    have e3 : (c1_2 d : ℝ) * (C1 * X + hTwoLeC * shareChannel) = (c1_2 d : ℝ) * C1 * X + ((c1_2 d : ℝ) * hTwoLeC) * shareChannel := by ring
    linarith
  have habs := hAStep |(k : ℝ)| ((c1_2 d : ℝ) * C1 * X) ((c1_2 d : ℝ) * hTwoLeC) hkReal (by positivity) hfin
  have hcast : (exponentialZeroBoundConstant A c1_2 n e d : ℝ) = 2 * (c1_2 d : ℝ) * C1 + ((c1_2 d : ℝ) * hTwoLeC) ^ 2 := by
    simp only [exponentialZeroBoundConstant, hOneLe2, hCTwoLe, hcBound3, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((c1_2 d : ℝ) * hTwoLeC) ^ 2 ≤ ((c1_2 d : ℝ) * hTwoLeC) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have hEstimate12 : (2 * (c1_2 d : ℝ) * C1 + ((c1_2 d : ℝ) * hTwoLeC) ^ 2) * X =
      2 * ((c1_2 d : ℝ) * C1 * X) + ((c1_2 d : ℝ) * hTwoLeC) ^ 2 * X := by ring
  rw [hEstimate12]
  linarith

end ArithmeticCore.Roth2.Subspace2
