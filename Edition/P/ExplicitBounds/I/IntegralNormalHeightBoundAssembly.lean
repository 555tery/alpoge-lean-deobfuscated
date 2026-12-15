/- Reading edition
Combines prime selection, relation size bounds, discriminant estimates, arithmetic
solutions, and null membership to derive bounded-weight and integral normal height bounds.
-/

import P.ExplicitBounds.A.ArithmeticRelationAndNullSpaceData
import P.Roth.N.NumberFieldPrimeSelectionTransfer
import P.Arithmetic.W.WittProductUnitAndHeightAssembly
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial _root_.NumberField ArithmeticCore

def productBound (B : ℕ → ℕ) (cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N q d t u : ℕ) : ℕ :=
  (B (5 * importedKappa22 N q d t u ^ 2) + 1) * (cF N q d t u + 1)

theorem bounded_weight_height_of_pointwise {B cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hO : ∀ N q d t u, 2 ≤ N → 1 ≤ d → NumberFieldPrimeSelectionBound d (MultiIndexPresentationVariable N q d
        (importedKappa5 N t)) (MultiIndexRelationIndex N q d (importedKappa5 N t))
      (importedKappa10 N q t + 1) (d + 1) (5 * importedKappa22 N q d t u ^ 2) (B N q d t u) (B N q d t u))
    (hW : PrimeSelectionTransferFiveMulSq) (hP : RelationSystemSizeBounds) (hD : DiscriminantHeightBounds) (hF :
        ArithmeticSolutionExistence cF) (hA : FinalNullMembership) :
    BoundedWeightNormalHeightBound fun N q d t u => (B N q d t u + 1) * (cF N q d t u + 1) := by
  intro N q d t u hN F _ _ hd basisData hB T fI fF y hy c a J hc hW2 hV hLogAux hLogLt hLogBound hPolyWitness hValEq hvol hBound
      ξ hξ hOrth
  by_contra hcon
  push_neg at hcon
  have hOneLeD : 1 ≤ d := by rw [← hd]; exact Module.finrank_pos
  obtain ⟨hCLarge, hcR, hdk, hKAux, hgk, hWeight⟩ := hP N q d t u hN hOneLeD
  obtain ⟨hD0, hD1⟩ := hD F q N basisData
  have hAuxPos : 0 < importedKappa22 N q d t u := by omega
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
  have hQMulLogDiscrLe : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ Q * matrixDiscriminantHeight basisData := mul_le_mul_of_nonneg_left
      hD1 hQNonneg
  have hsum : (Q : ℝ) * o + Q * matrixDiscriminantHeight basisData + o + matrixDiscriminantHeight basisData ≤ J := e1 ▸ hJ'
  have hQMulFactorNonneg : 0 ≤ (Q : ℝ) * matrixDiscriminantHeight basisData := mul_nonneg hQNonneg (by linarith only [hOneLeFactor])
  have hQONonneg : 0 ≤ (Q : ℝ) * o := mul_nonneg hQNonneg hONonneg
  have hQOLeJ : (Q : ℝ) * o ≤ J := by linarith only [hsum, hQMulFactorNonneg, hONonneg, hOneLeFactor]
  have hQLeJ : (Q : ℝ) ≤ J := by linarith only [hsum, hQLeQMulFactor, hQONonneg, hONonneg, hOneLeFactor]
  have hDiscrTermLeJ : (Q : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J := by
      linarith only [hsum, hQMulLogDiscrLe, hQONonneg, hONonneg, hOneLeFactor]
  have hOLeJ : o ≤ J := by linarith only [hsum, hQONonneg, hQMulFactorNonneg, hOneLeFactor]
  obtain ⟨z, hZ, M, M₀, hMAux, j₁, j₂, c', h', fd⟩ :=
    hF N q d t u hN F hd basisData hB T fI fF y hy c a J hc hW2 hV hLogAux hLogLt hLogBound hPolyWitness hValEq hvol (ho ▸
        hOLeJ) ξ hξ hOrth hcon
  rw [← ho] at fd
  have hOrder6 := hO N q d t u hN hOneLeD
  rw [← hQ] at hOrder6
  obtain ⟨p, hp, σ, hPNotDvd, hkp, hσ, hSigmaAux⟩ := hW d (MultiIndexPresentationVariable N q d (importedKappa5 N t))
      (MultiIndexRelationIndex N q d (importedKappa5 N
      t)) (importedKappa10 N q t + 1) (d + 1) (importedKappa22 N q d t u) Q Q
    hAuxPos hOrder6 F hd J z (specializedRelations N q d t (𝓞 F) basisData hZ M M₀ hMAux j₁ j₂)
        distinguishedPresentationVariable (multiIndexExponentSequence N q d t u)
    (multiIndexVariableWeight N q d t c' h') (multiIndexStageWeightBound N q d t u h')
        (exceptionalNormProduct z basisData M M₀) hQLeJ hDiscrTermLeJ (fun l => ⟨fd.size l,
        fd.weight l⟩)
    (fun i => ⟨hWeight _ _ _ _ _ _ _ _ i,
      fun a => (mul_le_mul_of_nonneg_left (fd.coeff i a) hQNonneg).trans hQOLeJ, fd.rel i⟩)
    (fun j hj => ⟨hgk j (by omega), (fd.sum_product_of_injective_placement j (by omega)).1,
        (fd.sum_product_of_injective_placement j (by omega)).2.1,
      (fd.sum_product_of_injective_placement j (by omega)).2.2⟩) fd.ne fd.small
  have hNoDivisor : ∀ {x : ℤ}, (p : ℤ) ∣ x → (x ∣ exceptionalNormProduct z basisData M M₀) → False := fun h1 h2 => hPNotDvd (h1.trans h2)
  have hPNotDvdM : ¬ (p : ℤ) ∣ M := fun h => hNoDivisor h ((dvd_mul_left _ _).mul_right _ |>.mul_right _)
  have hPNotDvdMZero : ¬ (p : ℤ) ∣ M₀ := fun h => hNoDivisor h ((dvd_mul_left _ _).mul_right _)
  have hDetConstCoeffNeZero : ∀ i f, (σ i (basisData f).det).coeff 0 ≠ 0 := fun i f =>
    HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (basisData f).det) (fun h =>
        hNoDivisor h (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _
      (Finset.mem_univ f)) _)) i
  obtain ⟨ex, hmem⟩ := hA N q d t u hN hOneLeD p hkp (𝓞 F) σ basisData hZ M M₀ hMAux j₁ j₂ fd.hShiftLe3 fd.hIndexNe4 hPNotDvdM
      hPNotDvdMZero hDetConstCoeffNeZero
    c' h' fd.hbHeight fd.hb
  have hz := hSigmaAux _ hmem
  have up := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (z MultiIndexPresentationVariable.energy)) (fun h => hNoDivisor h
    (((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hGReduction := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ (z MultiIndexPresentationVariable.g)) (fun h => hNoDivisor h
    (((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _).mul_right _))
  have hSecondReduction := HeightElimination.coeff_zero_ne_zero_of_prod_eq_int (hσ
      (z MultiIndexPresentationVariable.fifthSingleton)) (fun h => hNoDivisor h
    ((((dvd_mul_left _ _).mul_right _).mul_right _).mul_right _))
  simp only [map_prod, map_mul, map_pow, HeightElimination.ev_frobenius_lift_X] at hz
  exact Finset.prod_ne_zero_iff.2 (fun i _ => mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (pow_ne_zero _ (up i)))
    (pow_ne_zero _ (pow_ne_zero _ (hGReduction i)))) (pow_ne_zero _ (pow_ne_zero _ (hSecondReduction i)))) hz

theorem productBound_spec {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : UniformPrimeSelectionBound B)
    (hW : PrimeSelectionTransferFiveMulSq) (hP : RelationSystemSizeBounds) (hD : DiscriminantHeightBounds) (hF :
        ArithmeticSolutionExistence cF) (hA : FinalNullMembership) :
    BoundedWeightNormalHeightBound (productBound B cF) := by
  refine bounded_weight_height_of_pointwise (fun N q d t u hN hd => ?_) hW hP hD hF hA
  obtain ⟨hL, hR, hd, hm, -⟩ := hP N q d t u hN hd
  have h : importedKappa22 N q d t u ≤ 5 * importedKappa22 N q d t u ^ 2 :=
    (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact hO d _ _ _ _ _ (hL.trans h) (hR.trans h) (by omega) (Nat.succ_pos _) (hm.trans h)
    (hd.trans h)

theorem holds_productBound {B : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hO : UniformPrimeSelectionBound B) (hW :
    PrimeSelectionTransferFiveMulSq)
    (hP : RelationSystemSizeBounds) (hD : DiscriminantHeightBounds) (hF : ArithmeticSolutionExistence cF) (hA :
        FinalNullMembership) (hR : NormalHeightFromBoundedWeights) :
    IntegralNormalHeightBound (importedKappa30 (productBound B cF)) :=
  hR _ (productBound_spec hO hW hP hD hF hA)

theorem holds_productBound_of_vanishing {B growthBound2 : ℕ → ℕ} {cF : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : uniformIntegerVanishing B) (hO :
    numberFieldVanishingReduction growthBound2)
    (hOrder6 : PrimeSelectionOfIntegerVanishing) (hW : PrimeSelectionTransferFiveMulSq) (hP : RelationSystemSizeBounds)
        (hD : DiscriminantHeightBounds) (hF : ArithmeticSolutionExistence cF)
    (hA : FinalNullMembership) (hR : NormalHeightFromBoundedWeights) : IntegralNormalHeightBound (importedKappa30
        (productBound (importedKappa31 B growthBound2) cF)) :=
  holds_productBound (hOrder6 B growthBound2 hB hO) hW hP hD hF hA hR

end ArithBounds.SubspaceTheorem2
