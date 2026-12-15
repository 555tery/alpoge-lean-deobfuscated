/- Reading edition
Defines curve relations, admissibility conditions and explicit weight cutoffs, then
formulates Witt witness constructions and height reductions for superelliptic and smooth
plane curves.
-/

import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.Arithmetic.N.NumberFieldCurveHeightStatementsPart2
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError

noncomputable section
namespace ArithBounds.Curves2
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section
variable {R : Type} [CommRing R]

def fiveVariableEmbedding (G : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 5) R :=
  G.eval₂ (MvPolynomial.rename ![(0 : Fin 5), 2]).toRingHom (MvPolynomial.X 1)

def curveRelations (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![fiveVariableEmbedding G,
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]

end

structure WeightedMonicFormOverRing {R : Type} [CommRing R] (a N : ℕ) (G : (MvPolynomial (Fin 2) R)[X]) :
    Prop where
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  coeffHomogeneous : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

structure ReducedCurveData {K : Type} [Field K] (a N : ℕ) (G : (BinaryPolynomial K)[X]) (α β : K)
    (lam : BinaryPolynomial K) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  polyData : WeightedMonicForm a N G
  lamHomogeneous : lam.IsHomogeneous (a - 1)
  irreducible : Irreducible G
  commonDivisor : ∀ h : BinaryPolynomial K, h ∣ normInAdjoinRoot G (derivative G) →
    h ∣ normInAdjoinRoot G (weightedDirectionalDerivative G α β lam) → h.totalDegree + 2 * N < a * N * (N - 1)

def discriminantPower (a N : ℕ) : ℕ := 8 * a * N ^ 2

def witnessWeightBound (a N : ℕ) : ℕ := discriminantPower a N * (a * N + 2) + 2 * a * (N - 1)

def relationWeightCutoff (a N : ℕ) : ℕ := witnessWeightBound a N + 100 * a ^ 2 * N ^ 4 + 5

def curveSelectionDegreeBound (a N d : ℕ) : ℕ := 2 * (d + 1) * relationWeightCutoff a N

def fiveVariableWeights (a : ℕ) : Fin 5 → ℝ := ![1, a, 1, 1, 1]

abbrev fiveVariableWittDepth : Fin 5 → ℕ := fun _ => 2

def wittReduction {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

def SingleWittWitnessStatement : Prop :=
  ∀ (a N p : ℕ) [Fact p.Prime], relationWeightCutoff a N < p →
  ∀ (G : (MvPolynomial (Fin 2) (WittVector p (PrimeFieldClosure p)))[X]) (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) (α β : PrimeFieldClosure p) (lam : BinaryPolynomial (PrimeFieldClosure p)),
    WeightedMonicFormOverRing a N G →
    ReducedCurveData a N (G.map (MvPolynomial.map wittReduction)) α β lam →
    MvPolynomial.eval ![0, 1] (normInAdjoinRoot (G.map (MvPolynomial.map wittReduction))
      (derivative (G.map (MvPolynomial.map wittReduction)))) ≠ 0 →
    MvPolynomial.eval ![wittReduction (ζ 0), wittReduction (ζ 2)]
      (normInAdjoinRoot (G.map (MvPolynomial.map wittReduction))
        (derivative (G.map (MvPolynomial.map wittReduction)))) ≠ 0 →
    wittReduction (ζ 0) ≠ 0 → wittReduction m0 ≠ 0 →
    (∀ q, MvPolynomial.eval ζ (curveRelations G m0 q) = 0) →
    ∃ P : CoordPolynomial (PrimeFieldClosure p) fiveVariableWittDepth, P ∈ weightAtMost p fiveVariableWittDepth
        (PrimeFieldClosure p) 1 (relationWeightCutoff a N) ∧
      P ∈ weightAtMost p fiveVariableWittDepth (PrimeFieldClosure p) (fiveVariableWeights a) (witnessWeightBound a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {wittFrobeniusSubstitution p fiveVariableWittDepth (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (witnessWeightBound a N + 1)} ⊔
          ArithmeticCore.relationSpace p (PrimeFieldClosure p) 2 (relationWeightCutoff a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p fiveVariableWittDepth (PrimeFieldClosure p))
              (curveRelations G m0 q))) *
        weightAtMost p fiveVariableWittDepth (PrimeFieldClosure p) 1 (relationWeightCutoff a N) ∧
      ev (PrimeFieldClosure p) fiveVariableWittDepth ζ P ≠ 0

def ProductWittWitnessStatement : Prop :=
  ∀ (a N d k p : ℕ) [Fact p.Prime] {R : Type} [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (z : Fin 5 → R) (heightParam : ℝ), 0 ≤ heightParam →
    2 * d * relationWeightCutoff a N ≤ k →
    (∀ i, ∃ P : CoordPolynomial (PrimeFieldClosure p) fiveVariableWittDepth, P ∈ weightAtMost p fiveVariableWittDepth
        (PrimeFieldClosure p) 1 (relationWeightCutoff a N) ∧
      P ∈ weightAtMost p fiveVariableWittDepth (PrimeFieldClosure p) (fiveVariableWeights a) (witnessWeightBound a N) ∧
      P ∈ (Submodule.span (PrimeFieldClosure p)
            {wittFrobeniusSubstitution p fiveVariableWittDepth (PrimeFieldClosure p) (MvPolynomial.X 0) ^ (witnessWeightBound a N + 1)} ⊔
          ArithmeticCore.relationSpace p (PrimeFieldClosure p) 2 (relationWeightCutoff a N)
            (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p fiveVariableWittDepth (PrimeFieldClosure p))
              (curveRelations (G.map (MvPolynomial.map (σ i))) (σ i m0) q))) *
        weightAtMost p fiveVariableWittDepth (PrimeFieldClosure p) 1 (relationWeightCutoff a N) ∧
      ev (PrimeFieldClosure p) fiveVariableWittDepth (fun l => σ i (z l)) P ≠ 0) →
    ∃ nullPolynomial ∈ ArithmeticCore.null (ι := Fin 5 × Fin d) (κ := Fin 2 × Fin d) (φ := Unit) p (PrimeFieldClosure p) 2 k
        (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
          (fun l => wittVariables p (fun _ : Fin 5 × Fin d => 2) (PrimeFieldClosure p) (l, q.2)) (curveRelations G m0 q.1))
        (fun q => (fun l => heightParam * fiveVariableWeights a l) q.1) (fun _ => d * witnessWeightBound a N * heightParam)
        (fun j _ => (∏ i, wittFrobeniusSubstitution p _ _ (MvPolynomial.X ((fun _ : ℕ => (0 : Fin 5)) j, i))) ^
          (fun _ : ℕ => witnessWeightBound a N + 1) j) 1,
      ev (PrimeFieldClosure p) (fun _ : Fin 5 × Fin d => 2) (fun q => σ q.2 (z q.1)) nullPolynomial ≠ 0

def LargeHeightReductionStatement (boundFn2 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((boundFn2 a N d * (J₀ + Q + 1) : ℕ) : ℝ) *
        (1 + nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam +
          Real.log |(discr F : ℝ)|) < StatementData.ht t →
    ∃ (J : ℝ) (poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (heightParam : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ heightParam ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ heightParam * fiveVariableWeights a l * J ∧
        heightParam * fiveVariableWeights a l ≤ 1 / 5) ∧
      (∀ i, (curveRelations poly4 m0 i).totalDegree ≤ curveSelectionDegreeBound a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((curveRelations poly4 m0 i).coeff m : 𝓞 F) : F))) ≤ J) ∧
        MvPolynomial.eval z (curveRelations poly4 m0 i) = 0) ∧
      ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * witnessWeightBound a N * heightParam : ℝ) + 1 / curveSelectionDegreeBound a N d ≤
        (witnessWeightBound a N + 1 : ℕ) * (ArithmeticCore.integerLogHeight (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ ArithmeticCore.integerLogHeight M ≤ curveSelectionDegreeBound a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)), ¬ (p : ℤ) ∣ M →
        curveSelectionDegreeBound a N d < p →
        ∃ (α' β' : PrimeFieldClosure p) (homogeneousCoeffs : BinaryPolynomial (PrimeFieldClosure p)),
          WeightedMonicFormOverRing a N (poly4.map (MvPolynomial.map σ)) ∧
          ReducedCurveData a N ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))
            α' β' homogeneousCoeffs ∧
          MvPolynomial.eval ![0, 1]
            (normInAdjoinRoot ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))
              (derivative ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))))
                ≠ 0 ∧
          MvPolynomial.eval ![wittReduction (σ (z 0)), wittReduction (σ (z 2))]
            (normInAdjoinRoot ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))
              (derivative ((poly4.map (MvPolynomial.map σ)).map (MvPolynomial.map wittReduction))))
                ≠ 0 ∧
          wittReduction (σ (z 0)) ≠ 0 ∧ wittReduction (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval (fun l => σ (z l))
            (curveRelations (poly4.map (MvPolynomial.map σ)) (σ m0) q) = 0

def SuperellipticReductionStatement (cS : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N m a : ℕ) (F : Type) [Field F] [NumberField F], 2 ≤ N → 3 ≤ a * (N - 1) →
    (m = a * N ∨ m + 1 = a * N) → ∀ f : F[X], Squarefree f → f.natDegree = m →
      ∃ (G : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData a N G α β lam ∧
        nestedCoeffHeightSum G + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam ≤
          cS N m * (1 + univariateCoeffHeightSum f) ∧
        ∀ s t : F, s ^ N = f.eval t → G.eval₂ (MvPolynomial.eval ![1, t]) s = 0

def SmoothPlaneCurveReductionStatement (heightFactor2 : ℕ → ℕ) : Prop :=
  ∀ (N : ℕ) (F : Type) [Field F] [NumberField F], 4 ≤ N → ∀ G : MvPolynomial (Fin 3) F,
    ProjectiveSmoothnessCondition N G →
    ∃ (G' : (BinaryPolynomial F)[X]) (α β : F) (lam : BinaryPolynomial F), WeightedCurveData 1 N G' α β lam ∧
      nestedCoeffHeightSum G' + StatementData.ht α + StatementData.ht β + multivariateCoeffHeightSum lam ≤
        heightFactor2 N * (1 + multivariateCoeffHeightSum G) ∧
      ∀ P : Fin 3 → F, P ≠ 0 → MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
        StatementData.ht (P j / P i) ≤ heightFactor2 N * (1 + multivariateCoeffHeightSum G) ∨
        ∃ s t : F, G'.eval₂ (MvPolynomial.eval ![1, t]) s = 0 ∧
          StatementData.ht (P j / P i) ≤ heightFactor2 N * (1 + multivariateCoeffHeightSum G + StatementData.ht t)

end ArithBounds.Curves2
