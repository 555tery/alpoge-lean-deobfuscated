/- Reading edition
Defines the root approximation certificate, relation vanishing, factor evaluation
compatibility and depth two parameter choice, then combines them to obtain depth two
factor auxiliary existence.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def RootApproxCertificate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d ν : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), SquarefreeHomogeneousForm d F → 3 ≤ d → 1 ≤ ν →
    (d + ν + 2) ^ 5 < p → MonicPolynomialData.HasGoodReduction3 p 1 1 F → ¬ (p : ℤ) ∣ x * y * evalBinary F x y →
    ∃ (E : ℝ) (B : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth 2)),
      E ≤ (d + ν + 2) ^ 3 + Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ∧
      B ∈ weightAtMost p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (E - ((d + ν + 2) ^ 3 : ℕ)) ∧
      wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d + ν +
          2) ^ 3) * B ∈ exactWeight p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) 1 E ∧
      wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B ∈
        weightIdeal2 p (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth 2) 2 (binaryFormWittEval p 2 F) ν ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth 2) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ![x, y])
        (wittFrobeniusSubstitution p (binaryDepth 2) (PrimeCoordinates.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B) ≠ 0

def RelationIdealVanishes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : FactorSystemVar R → ℤ)
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : FactorSystemVar R => n), 1 ≤ n →
        (∀ j, eval z (factorRelations F R j) = 0) →
    P ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (wittFactorRelations p n R F) * weightAtMost p (fun _ :
        FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k →
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar R =>
        n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P = 0

def FactorSystemEvalCompat : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (A : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)),
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : FactorSystemVar (r ^ 2 + 1) =>
        n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (factorSystemPoint r F x y))
      (renameBinaryToFactorSystem p n (r ^ 2 + 1) A) = ev (PrimeCoordinates.PrimeFieldClosure p) (binaryDepth n)
          (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ![x, y]) A

def DepthTwoAuxConstruction : Prop :=
  MonicPolynomialData.BadPrimeHeightBound → RootApproxCertificate → boundedGraphApproximation →
      frobeniusYFactorReduction → frobeniusGroupPowerReduction → RelationIdealVanishes → FactorSystemEvalCompat →
      groupedExponentBounds → factorSplittingProperties → primePowerGroupProperties →
    commonPrimePowerDividesLeading → ∀ (d k r ν e h : ℕ), 3 ≤ d → 3 ≤ ν → (d + ν + 2) ^ 5 ≤ k → 8 * d * (d + 1) ≤ k → 2 ≤ r →
      (r ^ 2 + 1) * ((d + ν + 2) ^ 3 + e) ≤ k → Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e →
      uniformFactorAuxBound 2 d k r ((d + ν + 2) ^ 3) h e ν

def DepthTwoParameterChoice : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ h e ν : ℕ, factorParameterConditions 2 d (truncatedAuxDegreeBound 2 d t) (factorGroupingRadius 2 d t)
        ((d + ν + 2) ^ 3) h e ν (κ + 1 / ((t : ℝ) + 1))
        (1 / ((t : ℝ) + 1)) ∧
      3 ≤ ν ∧ (d + ν + 2) ^ 5 ≤ truncatedAuxDegreeBound 2 d t ∧ 8 * d * (d + 1) ≤ truncatedAuxDegreeBound 2 d t ∧
      Real.sqrt (2 * d) * (ν + 1 / 2) + 1 ≤ e

theorem depth_two_factor_aux_of_components (hN : DepthTwoParameterChoice) (hA : DepthTwoAuxConstruction) (hB :
    MonicPolynomialData.BadPrimeHeightBound) (hR : RootApproxCertificate)
    (hS : boundedGraphApproximation) (hY : frobeniusYFactorReduction) (hE : frobeniusGroupPowerReduction) (hDataZ :
        RelationIdealVanishes) (hM : FactorSystemEvalCompat) (h1 : groupedExponentBounds)
    (h2 : factorSplittingProperties) (h3 : primePowerGroupProperties) (h4 : commonPrimePowerDividesLeading) :
        depthTwoFactorAuxExistence := by
  intro d t hd κ hκ hβ
  obtain ⟨h, e, ν, hG, hν, h5, hAuxBound, he⟩ := hN d t hd κ hκ hβ
  exact ⟨_, h, e, ν, hG, hA hB hR hS hY hE hDataZ hM h1 h2 h3 h4 d _ _ ν e h hd hν h5 hAuxBound hG.2.2.2.2.2.2.2.2.2.2.2.1
    hG.2.2.2.2.2.2.2.2.2.1 he⟩

end ArithmeticCore.Roth2
