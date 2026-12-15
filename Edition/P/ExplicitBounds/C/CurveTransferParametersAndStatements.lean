/- Reading edition
Defines curve transfer constants and formulates the auxiliary construction for large
height solutions together with explicit polynomial bounds on the parameters.
-/

import P.Arithmetic.E.ExplicitCurveHeightStatementsPart2
import P.ExplicitBounds.P.PackagingStatementDefinitions
import P.Arithmetic.E.ExplicitParameterInequalities
import P.ExplicitBounds.L.LoweredSystemConstruction
import P.ExplicitBounds.L.LargeHeightIntegralCurveReduction
import P.ExplicitBounds.I.IntegralCoordinateTransferDefinitions

namespace ArithBounds.EffectiveMordell2
open ArithmeticCore
open D E

def curveHeightMultiplier : ℕ → ℕ → ℕ → ℕ := Curves2.integralReductionThreshold Curves2.cubicConstant
def instanceSize (a N d : ℕ) : ℕ := IntegralCoordinateTransfer.transferBound (Curves2.curveSelectionDegreeBound
    a N d)

end ArithBounds.EffectiveMordell2

noncomputable section
namespace ArithBounds.EffectiveMordell2
open ArithmeticCore
open E AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

section Field
open NumberField Polynomial D
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def LargeHeightAuxiliaryConstruction (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * Curves2.dataHeight G α β lam < StatementData.ht t → (J₀ : ℝ) ≤
        StatementData.ht t →
    ∃ (J : ℝ) (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (heightParam : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ heightParam ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ heightParam * Curves2.fiveVariableWeights a l * J ∧ heightParam *
          Curves2.fiveVariableWeights a l ≤ 1 / 5) ∧
      (∀ i, (Curves2.curveRelations poly4 m0 i).totalDegree ≤ Curves2.curveSelectionDegreeBound a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((Curves2.curveRelations poly4 m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (Curves2.curveRelations poly4 m0 i) = 0) ∧
      integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * Curves2.witnessWeightBound a N * heightParam : ℝ) + 1 / Curves2.curveSelectionDegreeBound a N d ≤
          (Curves2.witnessWeightBound a N + 1 : ℕ) * (integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ integerLogHeight M ≤ Curves2.curveSelectionDegreeBound a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
          Curves2.curveSelectionDegreeBound a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (homogeneousCoeffs : BinaryPolynomial (PrimeFieldClosure p)),
            Curves2.WeightedMonicFormOverRing a N (poly4.map
            (MvPolynomial.map σ)) ∧
          Curves2.ReducedCurveData a N ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves2.wittReduction)) α' β' homogeneousCoeffs ∧
          MvPolynomial.eval ![0, 1] (normInAdjoinRoot ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map
              Curves2.wittReduction))
            (derivative ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map
                Curves2.wittReduction)))) ≠ 0 ∧
          MvPolynomial.eval ![Curves2.wittReduction (σ (z 0)), Curves2.wittReduction (σ (z 2))]
            (normInAdjoinRoot ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map Curves2.wittReduction))
              (derivative ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  Curves2.wittReduction)))) ≠ 0 ∧
          Curves2.wittReduction (σ (z 0)) ≠ 0 ∧ Curves2.wittReduction (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (Curves2.curveRelations (poly4.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section SizeBounds
def WeightedHomogenizationSizeEstimates : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → instanceSize a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ WeightedHomogenization.sizeBound (instanceSize a N d) ∧
      2 * WeightedHomogenization.sizeBound (instanceSize a N d) + 2 ≤ (15 * a * N * d) ^ 288
def CurveHeightMultiplierBound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → curveHeightMultiplier a N d ≤
    (15 * a * N * d) ^ 40
end SizeBounds

end ArithBounds.EffectiveMordell2
