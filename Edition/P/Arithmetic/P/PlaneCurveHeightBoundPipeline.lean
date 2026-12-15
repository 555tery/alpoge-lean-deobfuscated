/- Reading edition
Defines the explicit parameter sizes and the chain of intermediate statements linking Witt
vanishing, grid extension, rule-system criteria and prime selection to explicit height
bounds for superelliptic and smooth plane curves.
-/

import P.Arithmetic.E.ExplicitCurveHeightStatements
import P.Arithmetic.S.SuperellipticHeightReductionStatements
import P.Arithmetic.V.VanishingThresholdsAndAbcReductions
import P.Elimination.E.EliminationBoundsAndGridVanishing
import P.Arithmetic.C.ConstantTupleRuleSystemConstruction
import P.Arithmetic.E.ExplicitLiftedConstraintThreshold
import P.Arithmetic.U.UniformComparisonScaleParameters
import P.Arithmetic.E.ExtendedWeightedPolynomialSystem
import P.Arithmetic.N.NumberFieldCoordinateReductionData
import P.Arithmetic.P.PrimeSelectionAndGramBoundAssembly
import P.Arithmetic.D.DiscriminantAndHeightBoundAssembly
import P.Arithmetic.I.InfinitePlaceShiftAndRootHeightBound
import P.Arithmetic.E.ExplicitCubicLiftBound
import P.Arithmetic.V.VectorFieldDerivativeHeights
import P.Arithmetic.F.FactorReductionComplexityBound
import P.Arithmetic.W.WittSpecializationBoundAssembly
import P.Arithmetic.H.HomogeneousEvaluationAndReductionBounds

namespace ArithmeticCore.ControlledApproximation
open D E

def scaledRecursiveBound (r n M : ℕ) : ℕ := ConstantTuple2.recursiveBound n (r * M)
def variableCount (r c f s : ℕ) : ℕ := r + c + s * f + s * r + 1
def comparisonDegree (b n k : ℕ) : ℕ := 2 * k * UniformDimensionBounds.importedComparisonConstant b n (20 * k ^ 4)
def auxiliarySize (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def admissibleScale (b k : ℕ) : ℕ := (2 * k + 2) ^ (7 * b + 13)
def degreeParameter2 (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)
def explicitHeightThreshold : ℕ → ℕ → ℕ → ℕ :=
  combinedFactorBound (combinedConst (combinedBound2 degreeParameter2) cubicBound)
    (combinedHeightConstant (resultantHeightConstant degreeParameter2) quarticBound) (eliminationHeightConstant degreeParameter2)
def complexityBlockSize (a N d : ℕ) : ℕ := importedBlockSize (scaledPrimeThreshold a N d)
def blockAdmissibleScale (a N d : ℕ) : ℕ := admissibleScale (24 * d + 28) (PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d))
def auxiliaryDegree (a N d : ℕ) : ℕ := comparisonDegree (24 * d + 28) 2 (blockAdmissibleScale a N d)
def combinedScale (a N d : ℕ) : ℕ := (auxiliarySize (auxiliaryDegree a N d) + 1) * blockAdmissibleScale a N d
def residueRatio (a N d : ℕ) : ℕ := explicitHeightThreshold a N d * ((combinedScale a N d + 1 + 1) * complexityBlockSize a N d + 1)
def shift (a N d : ℕ) : ℕ := max (max (InfiniteDepthScaling.liftedConstraintThreshold 2 (auxiliaryDegree a N d)) (combinedScale a N d))
  ((10 ^ 4 * complexityBlockSize a N d ^ 8 * (combinedScale a N d + 1)) ^ 2)

end ArithmeticCore.ControlledApproximation

noncomputable section
namespace ArithmeticCore.ControlledApproximation
open E AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

section Calculus
open MvPolynomial ConstantTuple2

def WittPointVanishing : Prop := ∀ (r n M p : ℕ) [Fact p.Prime], scaledRecursiveBound r n M < p →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : CoordPolynomial K fun _ : Fin r => n),
    0 < θ → N ≤ M * θ → Q ∈ weightAtMost p _ K 1 N →
    (∀ ω : Fin r → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ scaledRecursiveBound r n M) → Q ∈ translatedWeightAbove _ K (integerWittPoint p K ω) 1 θ) → Q = 0

def WittVanishingImpliesGridExtension : Prop := WittPointVanishing → PolynomialElimination.GridExtension scaledRecursiveBound

def RuleSystemPrimeCriterionHolds : Prop := ∀ (T : RuleSystem) (b : ℕ), T.WellFormed → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b →
  ruleSystemPrimeCriterion T (InfiniteDepthScaling.liftedConstraintThreshold T.n (comparisonDegree b T.n T.k)) (auxiliarySize (comparisonDegree b T.n T.k))

structure AdmissibleScale (r b n s k R : ℕ) : Prop where
  hundred_le_lam : 100 * k ^ 3 + 24 ≤ R
  count : baseSet2 k s s / R < (errorThreshold2 k s / 2) ^ b
  theta : 3 ≤ errorThreshold2 k s * R
  exists_bounded_coeffs_det_ne_zero : scaledRecursiveBound r n (depthScaleCeiling k s) < R
  log : (k + 1 : ℝ) * Real.log ((hRename2 r n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * R
  cmFieldPropertiesProof : (k + 2) ^ s * ((1 + (scaledRecursiveBound r n (depthScaleCeiling k s) + 1) ^ r) + 4) ≤ R

def CoordinateVanishingFromRules : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k b R J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    variableCount (Fintype.card ι) (Fintype.card κ) (Fintype.card φ) s * n ≤ b → AdmissibleScale (Fintype.card ι) b n s k R →
    (∀ T : RuleSystem, T.WellFormed → (∀ l, T.τ l ≤ 1) → Fintype.card T.ι * T.n ≤ b → T.n = n → T.k = R → ruleSystemPrimeCriterion T J₀ Q) →
    coordinateVanishingCriterion ι κ φ n s k (max J₀ ((Q + 1) * R)) ((Q + 1) * R)

def GridExtensionImpliesCoordinateVanishing : Prop := PolynomialElimination.GridExtension scaledRecursiveBound → CoordinateVanishingFromRules

def AdmissibleScaleExists : Prop := ∀ r b k : ℕ, 1000 ≤ k → r ≤ k → 3 * r ≤ b → 1 ≤ b → AdmissibleScale r b 2 1 k (admissibleScale b k)

def CoordinateVanishingToPrimeSelection : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    coordinateVanishingCriterion (PositivelyHomogeneous.ExtendedIndex2 ι φ s) (PositivelyHomogeneous.RelationIndex κ φ s) φ n s (PositivelyHomogeneous.hSecondCoord k) J₀ Q →
    PrimeSelectionBound ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

def NumberFieldPrimeSelectionInstance : Prop := ∀ a N d : ℕ,
  NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (D.scaledPrimeThreshold a N d) (shift a N d) ((combinedScale a N d + 1 + 1) * complexityBlockSize a N d)

def PrimeSelectionAssembly : Prop := RuleSystemPrimeCriterionHolds → CoordinateVanishingFromRules → AdmissibleScaleExists → CoordinateVanishingToPrimeSelection → numberFieldVanishingReduction importedBlockSize → NumberFieldPrimeSelectionInstance
end Calculus

section Field
open NumberField Polynomial D
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def WittSolutionBound (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * curveComplexity G α β lam < StatementData.ht t → (J₀ : ℝ) ≤ StatementData.ht t →
    ∃ (J : ℝ) (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (epsilon6 : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ epsilon6 ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ epsilon6 * wt a l * J ∧ epsilon6 * wt a l ≤ 1 / 5) ∧
      (∀ i, (rho2 ParameterInputIndex m0 i).totalDegree ≤ scaledPrimeThreshold a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((rho2 ParameterInputIndex m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (rho2 ParameterInputIndex m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * degreeBound17 a N * epsilon6 : ℝ) + 1 / scaledPrimeThreshold a N d ≤ (degreeBound17 a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ scaledPrimeThreshold a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M → scaledPrimeThreshold a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (bivariatePoly3 : BinaryPolynomial (PrimeFieldClosure p)), HomogeneousMonicForm a N (ParameterInputIndex.map (MvPolynomial.map σ)) ∧
          NondegenerateCurveData a N ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)) α' β' bivariatePoly3 ∧
          MvPolynomial.eval ![0, 1] (normInAdjoinRoot ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
            (derivative ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)))) ≠ 0 ∧
          MvPolynomial.eval ![wittConstCoeff (σ (z 0)), wittConstCoeff (σ (z 2))]
            (normInAdjoinRoot ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff))
              (derivative ((ParameterInputIndex.map (MvPolynomial.map σ)).map (MvPolynomial.map wittConstCoeff)))) ≠ 0 ∧
          wittConstCoeff (σ (z 0)) ≠ 0 ∧ wittConstCoeff (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l)) (rho2 (ParameterInputIndex.map (MvPolynomial.map σ)) (σ m0) q) = 0

def AuxiliaryConstructionFromInputs : Prop := NormCoeffBoundStatement degreeParameter2 → IntegralPointConstructionStatement cubicBound → WittSolutionBound explicitHeightThreshold

def HeightBoundFromAuxiliary : Prop := WittSolutionBound explicitHeightThreshold → AuxPolynomialModPStatement → EmbeddingProductNonvanishingStatement → NumberFieldPrimeSelectionInstance →
  ∀ a N d, WeightedParameterHeightBound a N d (residueRatio a N d) (shift a N d)
end Field

section CutParameters
def BlockSizeAndCardBounds : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → complexityBlockSize a N d ≤ (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d) ∧ 2 * PositivelyHomogeneous.hSecondCoord (complexityBlockSize a N d) + 2 ≤ (15 * a * N * d) ^ 288
def ComparisonDegreeBound : Prop := ∀ b R : ℕ, 52 ≤ b → (2 * b) ^ (7 * b) ≤ R → comparisonDegree b 2 R ≤ R ^ (602 * b ^ 2)
def CombinedParameterNumericBound : Prop := 200 * combinedParameterBound 2000 2 ^ 2 ≤ 11 * 10 ^ 25
def HeightThresholdBound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → explicitHeightThreshold a N d ≤ (15 * a * N * d) ^ 40
def ExplicitHeightConstantsBound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d →
  residueRatio a N d ≤ (15 * a * N * d) ^ (10 ^ 13 * d ^ 3) ∧ shift a N d ≤ (15 * a * N * d) ^ (10 ^ 38 * d ^ 3)
def ConstantBoundsAssembly : Prop := BlockSizeAndCardBounds → ComparisonDegreeBound → CombinedParameterNumericBound → HeightThresholdBound → ExplicitHeightConstantsBound
end CutParameters

def ExplicitCurveHeightFromBounds : Prop :=
  (∀ a N d, WeightedParameterHeightBound a N d (residueRatio a N d) (shift a N d)) → ExplicitHeightConstantsBound → ExplicitCurveHeightBound
def SuperellipticHeightConsequence : Prop := D.SuperellipticHeightReduction (fun _ m => m + 2) → ExplicitCurveHeightBound → SuperellipticHeightBound
def SmoothPlaneCurveConsequence : Prop := D.SmoothPlaneCurveHeightReduction (fun N => 100 * (N + 1) ^ 6) → ExplicitCurveHeightBound → PlaneCurveHeightBound2

end ArithmeticCore.ControlledApproximation
