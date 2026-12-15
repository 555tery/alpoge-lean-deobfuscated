/- Reading edition
Defines Witt frame substitutions, chart maps and order bounds, states the degree,
vanishing, divisibility and auxiliary polynomial propositions, and chains the component
reductions into a certificate family.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates
import P.Elimination.E.ExplicitWittGridAndEliminationBounds
import P.CoordinateModels.S.SectorMatrixVanishingOrder
import Q.AdditionalResults.N.NonzeroSolutionByMassComparison
import Q.AdditionalResults.G.GeometricSeriesMassBounds
import Q.AdditionalResults.S.ShiftedTeichmullerExpansions

namespace ArithmeticCore.AuxiliaryPolynomials
def certificateDepth (l : ℕ) : ℕ := 2 ^ (l - 3)
def ambientDegree (l : ℕ) : ℕ := (16 * l + 34) * (certificateDepth l + 1) ^ 2
def certificateDegreeAtLevel (l : ℕ) : ℕ := PolynomialElimination.certificateDegreeBound 2 (certificateDepth l) (ambientDegree l)
end ArithmeticCore.AuxiliaryPolynomials

open MvPolynomial
noncomputable section
namespace ArithmeticCore.AuxiliaryPolynomials
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def wittMatrixSubstitution (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : CoordPolynomial K (constantDepth 2 (m +
    1)) →ₐ[K] CoordPolynomial K (constantDepth 2 (m + 1)) :=
  ev K _ (WittAuxiliary.act2 B' (wittVariables p (constantDepth 2 (m + 1)) K))
def chart2 (e : ℕ) : CoordPolynomial K (constantDepth 2 (m + 1)) →ₐ[K] CoordPolynomial K (constantDepth 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((wittVariables p (constantDepth 2 (m + 1)) K 0).coeff 0) *
      WittAuxiliary.oneUnitWitt p (wittVariables p (constantDepth 2 (m + 1)) K 0).coeff ^ e,
          wittVariables p (constantDepth 2 (m + 1)) K 1]
def wittSubstFamily (e : ℕ) : CoordinateFamily p (Fin 2) (CoordPolynomial K (constantDepth 3 (m + 1))) :=
  ![wittVariables p (constantDepth 3 (m + 1)) K 1 ^ e * wittVariables p (constantDepth 3 (m + 1)) K 2,
      wittVariables p (constantDepth 3 (m + 1)) K 0]
def chartOrderBound (e g : ℕ) (Q : CoordPolynomial K (constantDepth 2 (m + 1))) : Prop :=
  ∀ a ∈ (chart2 p K m e Q).support, g + slotDegree p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def levelWeightedDegree (p m : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : CoordIndex (constantDepth 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def FrameSubstitutionWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m :
    ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : WittMultiIndex (constantDepth 2 (m + 1))), ∀ b ∈ (wittMatrixSubstitution p K m B' (monomial a 1)).support,
    slotDegree p b 0 + slotDegree p b 1 = slotDegree p a 0 + slotDegree p a 1 ∧ levelWeightedDegree p m b ≤ levelWeightedDegree p m a

def ChartSubstitutionWeightBounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m :
    ℕ) (e : ℕ) (a : WittMultiIndex (constantDepth 2 (m + 1))),
  (∀ b ∈ (chart2 p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = slotDegree p a 0 ∧ slotDegree p b 1 = slotDegree p a 1 ∧
    levelWeightedDegree p m b ≤ levelWeightedDegree p m a) ∧ chartOrderBound p K m 1 0 (monomial a 1)

def existsVanishingPolynomial : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → HarmonicDegreeBound q m D i N T →
  ∃ P : CoordPolynomial K (constantDepth 2 (m + 1)), P ≠ 0 ∧ P ∈ exactWeight p _ K 1 N ∧
      ∀ v, wittMatrixSubstitution p K m (B' v) P ∈ weightAtLeast p _ K (indicatorWeight2 {0}) (D + i) ∧
    ∀ e, 1 ≤ e → chartOrderBound p K m e ((e - 1) * (D * p ^ m)) (wittMatrixSubstitution p K m (B' v) P)

def chartOrderDivisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g :
    ℕ) (Q : CoordPolynomial K (constantDepth 2 (m + 1))),
  ¬ p ∣ e → chartOrderBound p K m e g Q → X (parameterCoord m) ^ g ∣ ev K _ (wittSubstFamily p K m e) Q

def derivativeDivisibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' :
    Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : CoordPolynomial K (constantDepth 2 (m + 1))) (I : WittMultiIndex (constantDepth 2 (m + 1))), B' * B = 1 →
  X (parameterCoord m) ^ g ∣ ev K _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) P →
  X (parameterCoord m) ^ g ∣ X (parameterCoord m) ^ ((e + m) * (slotDegree p I 0 + slotDegree p I 1)) *
      ev K _ (WittAuxiliary.act2 B' (wittSubstFamily p K m e)) (D p K I P)

def AuxiliaryPolynomialExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m :
    ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → HarmonicDegreeBound 3 m D i N T → ∃ P : CoordPolynomial K (constantDepth 2 (m + 1)), P ≠ 0 ∧ P ∈ exactWeight p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight2 {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ vanishingConditions p K m v e ((e - 1) * D)

def vanishingPolynomialReduction : Prop := countingInequality → FrameSubstitutionWeightBounds →
    ChartSubstitutionWeightBounds → existsVanishingPolynomial
def auxiliaryPolynomialReduction : Prop := existsVanishingPolynomial → chartOrderDivisibility → derivativeDivisibility →
    AuxiliaryPolynomialExistence
def certificateReduction : Prop := harmonicBalanceInstance → AuxiliaryPolynomialExistence →
    PolynomialElimination.Elimination → CertificateFamily 4 certificateDepth certificateDegreeAtLevel

theorem assemble_auxiliary_polynomial_and_certificates (mean : meanWeightEstimate) (tail : tailWeightEstimate)
    (pole : tailToPoleReduction) (count : countingReduction)
    (hExplicitHarmonicBound : harmonicBalanceInstance) (frame : FrameSubstitutionWeightBounds) (chart2 :
        ChartSubstitutionWeightBounds) (ex : vanishingPolynomialReduction) (wittSubstFamily : chartOrderDivisibility)
    (deriv : derivativeDivisibility) (aux : auxiliaryPolynomialReduction) (cert : certificateReduction) :
    AuxiliaryPolynomialExistence ∧ (PolynomialElimination.Elimination → CertificateFamily 4 certificateDepth certificateDegreeAtLevel) :=
  have h := aux (ex (count mean (pole tail)) frame chart2) wittSubstFamily deriv
  ⟨h, cert hExplicitHarmonicBound h⟩

end ArithmeticCore.AuxiliaryPolynomials
