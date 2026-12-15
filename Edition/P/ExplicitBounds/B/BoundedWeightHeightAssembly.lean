/- Reading edition
Combines prime selection, presentation bounds, discriminant estimates and auxiliary
hypotheses to bound the height of orthogonal vectors under restricted infinite-place
weights.
-/

import P.ExplicitBounds.A.AuxiliaryRelationsAndNullConditions
import P.Roth.N.NumberFieldPrimeSelectionTransfer
import P.Arithmetic.W.WittProductUnitAndHeightAssembly

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField ArithmeticCore

theorem bounded_weight_height_of_prime_bounds {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → NumberFieldPrimeSelectionBound d (PresentationVariable N q d)
        (PresentationEquation N q d) (wittOrder N q t + 1) (d + 1)
      (5 * complexityBound N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : PrimeSelectionTransferFiveMulSq) (hP : AuxiliaryComplexityBounds) (hD : DiscriminantHeightBounds) (hF :
        IntegralSolutionExistence cF) (hA : AuxiliaryNullMembership) :
    boundedWeightOrthogonalHeightBound fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd basisData hB T fI fF y hy c a J hc hW2 hV hLogAux hLogLt hLogBound hPolyWitness hValEq hvol hBound
      hT ξ hξ hOrth
  by_contra hcon
  push_neg at hcon
  have hOneLeD : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hCLarge, hcR, hdk, hKAux, hgk, hWeight⟩ := hP N q d t u hN hOneLeD
  obtain ⟨hD0, hD1⟩ := hD F q N basisData
  have hParamPos : 0 < complexityBound N q d t u := by omega
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = B N q d t u := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = (cF N q d t u : ℝ) * matrixDiscriminantHeight basisData := ⟨_, rfl⟩
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ cF N q d t u := Nat.cast_nonneg _
  have hOneLeFactor : (1 : ℝ) ≤ matrixDiscriminantHeight basisData := by linarith
  have hJ' : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixDiscriminantHeight basisData ≤ J := by
    simp only [← hQ] at hBound
    push_cast at hBound
    exact hBound
  have e1 : ((Q : ℝ) + 1) * ((cF N q d t u : ℝ) + 1) * matrixDiscriminantHeight basisData =
      Q * o + Q * matrixDiscriminantHeight basisData + o + matrixDiscriminantHeight basisData := by rw [ho]; ring
  have hONonneg : 0 ≤ o := by rw [ho]; positivity
  have hQLeQMulFactor : (Q : ℝ) ≤ Q * matrixDiscriminantHeight basisData := le_mul_of_one_le_right hQNonneg hOneLeFactor
  have hDiscrTermLeQMulFactor : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * matrixDiscriminantHeight basisData :=
      mul_le_mul_of_nonneg_left hD1 hQNonneg
  have hsum : (Q : ℝ) * o + Q * matrixDiscriminantHeight basisData + o + matrixDiscriminantHeight basisData ≤ J := e1 ▸ hJ'
  have hQMulFactorNonneg : 0 ≤ (Q : ℝ) * matrixDiscriminantHeight basisData := mul_nonneg hQNonneg (by linarith only [hOneLeFactor])
  have hQONonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg hQNonneg hONonneg
  have hQOLeJ : (Q : ℝ) * o ≤ J := by linarith only [hsum, hQMulFactorNonneg, hONonneg, hOneLeFactor]
  have hQLeJ : (Q : ℝ) ≤ J := by linarith only [hsum, hQLeQMulFactor, hQONonneg, hONonneg, hOneLeFactor]
  have hDiscrTermLeJ : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
    linarith only [hsum, hDiscrTermLeQMulFactor, hQONonneg, hONonneg, hOneLeFactor]
  have hOLeJ : o ≤ J := by linarith only [hsum, hQONonneg, hQMulFactorNonneg, hOneLeFactor]
  obtain ⟨z, hZ, M, M₀, hMAux, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd basisData hB T fI fF y hy c a J hc hW2 hV hLogAux hLogLt hLogBound hPolyWitness hValEq hvol
        (ho ▸ hOLeJ) hT ξ hξ hOrth hcon
  rw [← ho] at fd
  have hOBound := hO N q d t u hN hOneLeD
  rw [← hQ] at hOBound
  obtain ⟨p, hp, σ, hPNotDvdProduct, hkp, hσ, hSigmaAux⟩ := hW d (PresentationVariable N q d) (PresentationEquation N q d)
      (wittOrder N q t + 1) (d + 1)
      (complexityBound N q d t u) Q Q
    hParamPos hOBound F hd J z (auxiliaryRelations N q d t (𝓞 F) basisData hZ M M₀ hMAux j₁ j₂) distinguishedVariable
        (nullExponent N q d t u)
    (variableWeight N q d t c' h') (nullWeightThreshold N q d t u h') (normProduct z basisData M M₀) hQLeJ hDiscrTermLeJ
        (fun l => ⟨fd.size l, fd.weight l⟩)
    (fun i => ⟨hWeight _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hQNonneg).trans hQOLeJ, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.sum_product_of_injective_placement j (by omega)).1,
        (fd.sum_product_of_injective_placement j (by omega)).2.1,
      (fd.sum_product_of_injective_placement j (by omega)).2.2⟩) fd.ne fd.small
  have hNoDivisorMultipleOfP : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ normProduct z basisData M M₀) → False := fun h1 h2 =>
      hPNotDvdProduct (h1.trans h2)
  have hPNotDvdM : ¬ (p : ℤ) ∣ M := fun h => hNoDivisorMultipleOfP h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hPNotDvdMZero : ¬ (p : ℤ) ∣ M₀ := fun h => hNoDivisorMultipleOfP h ((dvd_mul_left _ _).mul_right _)
  have hDetConstCoeffNeZero : ∀ i f, (σ i (basisData f).det).coeff 0 ≠ 0 := fun i f =>
    HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (basisData f).det) (fun h =>
        hNoDivisorMultipleOfP h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hOneLeD p hkp
      (𝓞 F) σ basisData hZ M M₀ hMAux j₁ j₂ fd.hShiftLe3 fd.hIndexNe4 hPNotDvdM hPNotDvdMZero hDetConstCoeffNeZero
    c' h' fd.hbHeight fd.hb
  have hz := hSigmaAux _ hmem
  have up := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (z PresentationVariable.energy)) (fun h => hNoDivisorMultipleOfP h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hSigmaZG := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (z PresentationVariable.g)) (fun h => hNoDivisorMultipleOfP h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hSigmaZAux := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (z PresentationVariable.fifthSingleton))
      (fun h => hNoDivisorMultipleOfP h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, HeightElimination.ev_frobenius_lift_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ =>
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (hSigmaZG i)))) (pow_ne_zero _ (pow_ne_zero _ (hSigmaZAux i)))) hz

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
