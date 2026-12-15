/- Reading edition
Defines Witt evaluations, lifted polynomial products, and weight bounds, then formulates
the implications needed to construct certificates and establish membership in the final
null space.
-/

import P.ExplicitBounds.A.ArithmeticRelationAndNullSpaceData
import P.ExplicitBounds.W.WittInverseAndMinorReductionDefs
import P.ExplicitBounds.I.IteratedWittNullSpaceClosure
import P.ExplicitBounds.A.AuxiliaryPolynomialVanishingSpecs
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def wittRelationFamily (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    CoordinateFamily p (MultiIndexRelationIndex N q d (importedKappa5 N t) × Fin d) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin
        d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2))
    (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x.1)

def wittRowCombination (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d (importedKappa5
      N t) × Fin d => m)
    (a b) * wittVariables p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        m) (PrimeCoordinates.PrimeFieldClosure p) (MultiIndexPresentationVariable.y b j, i)

def energyScaledEvaluation (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N =>
        m) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N
        t) × Fin d => m :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.energy,
      i)) ^ importedKappa12 N q d t *
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m) (wittRowCombination p N q d t m i a) P

def inverseMappedMatrix (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin
    N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹
end

def liftedEnergyGProduct2 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d,
      X (MultiIndexPresentationVariable.energy, i) ^ importedKappa12 N q d t * X (MultiIndexPresentationVariable.g,
      i) ^ importedKappa16 N q
          d t)

def liftedBinaryFormProduct (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d,
      aeval ![X (MultiIndexPresentationVariable.a, i), X (MultiIndexPresentationVariable.fifthSingleton, i)] (h i))

def evaluationWeightBound (N q d t : ℕ) : ℕ :=
  (importedKappa12 N q d t * (importedKappa13 N q d t + 1) + importedKappa14 N q d t + importedKappa15 N q t +
      importedKappa20 N q t + 4) ^ 4

def halfKappa22 (N q d t u : ℕ) : ℕ := importedKappa22 N q d t u / 2

def WeightedEvaluationReduction : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], importedKappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      Fin N => importedKappa10 N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ importedKappa14 N q d t →
    (∀ f j, ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
        (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i
        f)) P ∈
      weightAtLeast p _ _ (indicatorWeight2 {j}) (importedKappa9 N q t * importedKappa12 N q d t)) →
    ∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : MultiIndexPresentationVariable N q d
        (importedKappa5 N t) × Fin d => importedKappa10 N q t + 1,
      R' ∈ weightAtMost p _ _ 1 (evaluationWeightBound N q d t) ∧ R' ∈ weightAtMost p _ _ (fun x =>
          multiIndexVariableWeight N q d t c h' x.1) (multiIndexStageWeightBound N
          q d t u h' 0 / d) ∧
      energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a P - R' ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1)) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t)

def ExactWeightEvaluationReduction : Prop :=
  DerivativePreservesVanishing → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact
      p.Prime], importedKappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ :
      Fin N => importedKappa10 N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ importedKappa14 N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ importedKappa5 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (twistFamily p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixActionFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (importedKappa10 N q t) N (inverseMappedMatrix p N q d σ B i
              f)) P) ∈
        vanishingOrderSubmodule p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t) N
            ((importedKappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - importedKappa8 N q) *
            importedKappa12 N q d t +
          (importedKappa10 N q t + 1) * (importedKappa5 N t + 1))) →
    energyScaledEvaluation p N q d t (importedKappa10 N q t + 1) i a P ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
          (PrimeCoordinates.PrimeFieldClosure p) (X (MultiIndexPresentationVariable.squareInterp,
          i)) ^ importedKappa12 N q d t} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
              weightAtMost p _ _ 1 (evaluationWeightBound N q d t)

def BinaryFormCertificateExistence : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], importedKappa22 N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ importedKappa16 N q d t) ∧
    liftedEnergyGProduct2 p N q d t * liftedBinaryFormProduct p N q d t h ∈
      (specializedNullSpace p N q d (importedKappa5 N t) σ (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2
          j₁ j₂)
          (multiIndexVariableWeight N q d t c h') (multiIndexStageWeightBound N q d t u h') (multiIndexExponentSequence N q d t u) 1 ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
          (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))) *
        weightAtMost p _ _ 1 (halfKappa22 N q d t u)

def LiftedRelationsMembership : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector
      p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (x : MultiIndexRelationIndex N q d (importedKappa5 N t)) (i : Fin d), 1 ≤ importedKappa22 N q d t u →
    wittFrobeniusSubstitution p (fun _ : MultiIndexPresentationVariable N q d (importedKappa5 N t) × Fin d =>
        importedKappa10 N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (map ((iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p (importedKappa10 N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (specializedRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x))) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (importedKappa10 N q t + 1) (importedKappa22 N q d t u)
        (wittRelationFamily p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (importedKappa10 N q t + 1))

def BinaryFormCertificateAssembly : Prop :=
  AuxiliaryPolynomialExists → DerivativePreservesVanishing → DerivativePreservesLowerWeight →
      SignedMinorReductionStatement → LiftedRelationsMembership
      → WeightedEvaluationReduction → ExactWeightEvaluationReduction →
      BinaryFormCertificateExistence

def CertificateWeightBudget : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (importedKappa12 N q d t + importedKappa16 N q d t) : ℕ) +
        4 * (importedKappa18 N q d t u (d + 1) + importedKappa19 N q d t u (d + 1) + importedKappa16 N q d t +
            2) ≤ halfKappa22 N q d t u ∧
      2 * halfKappa22 N q d t u ≤ importedKappa22 N q d t u

def FinalNullMembershipAssembly : Prop := BinaryFormCertificateExistence → ProductNullSpaceClosure →
    CertificateWeightBudget → LiftedRelationsMembership → FinalNullMembership

end ArithBounds.SubspaceTheorem2
