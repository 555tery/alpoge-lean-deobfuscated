/- Reading edition
Defines Witt relation families, row combinations and inverse mapped matrices over residue
fields, explicit weight budgets, and statements on weighted evaluation reduction,
certificate existence and lifted relation membership.
-/

module
public import P.Roth.S.SpecializedArithmeticRelationSystem
public import P.Roth.W.WittCofactorsAndMinorElimination
public import P.Roth.P.ProductNullSpaceClosureSpecification
public import P.Roth.W.WittMatrixActionVanishingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def specializedWittRelations (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R)
    (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N) (m : ℕ) :
    CoordinateFamily p (RelationIndex2 N q d (rankBound2 N t) × Fin d) (CoordPolynomial
        (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => m) :=
  fun x => eval₂ ((WittVector.map C).comp (σ x.2))
    (fun l => wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        m) (PrimeCoordinates.PrimeFieldClosure p) (l, x.2))
    (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x.1)

def wittRowCombination (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordinateFamily p (Fin N) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ :
        VariableIndex2 N q d (rankBound2 N t) × Fin d => m) :=
  fun j => ∑ b, WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d => m)
    (a b) * wittVariables p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        m) (PrimeCoordinates.PrimeFieldClosure p) (VariableIndex2.y b j, i)

def energyWeightedEvaluation2 (m : ℕ) (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p))
    (P : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N =>
        m) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d
        (rankBound2 N t) × Fin d => m :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.energy, i)) ^ relationDegree N q d t *
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin N => m) (wittRowCombination p N q d t m i a) P

def inverseMappedMatrix (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (B : Fin q →
    Matrix (Fin N) (Fin N) R) (i : Fin d)
    (f : Fin q) : Matrix (Fin N) (Fin N) (WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :=
  ((B f).map (σ i))⁻¹
end

def energyGProductLift (p : ℕ) [Fact p.Prime] (N q d t : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d, X (VariableIndex2.energy,
      i) ^ relationDegree N q d t * X (VariableIndex2.g, i) ^ importedOrder N q d t)

def binaryPolynomialProductLift (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (h : Fin d → MvPolynomial (Fin 2)
    (PrimeCoordinates.PrimeFieldClosure p)) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1 :=
  wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i : Fin d, aeval ![X (VariableIndex2.a,
      i), X (VariableIndex2.oneFour, i)] (h i))

def relationMultiplierWeightBound (N q d t : ℕ) : ℕ :=
  (relationDegree N q d t * (approxDenominator N q d t + 1) + degreeProduct N q d t + maxExponent2 N q t + controlCount N q t + 4) ^ 4

def halfRelationWeightBound (N q d t u : ℕ) : ℕ := totalSize N q d t u / 2

def BoundedRelationProductMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], totalSize N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ degreeProduct N q d t →
    (∀ f j, ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p)
        (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f)) P ∈
      weightAtLeast p _ _ (indicatorWeight2 {j}) (exponentScale N q t * relationDegree N q d t)) →
    ∃ R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1,
      R' ∈ weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t) ∧ R' ∈ weightAtMost p _ _ (fun x =>
          variableWeightBound N q d t c h' x.1) (slotHeightSeq N q d t u h' 0 / d) ∧
      energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a P - R' ∈
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1)) *
              weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t)

def DerivativeLossRelationMembership : Prop :=
  DerivativeVanishingOrderLoss → ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], totalSize N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    ¬ (p : ℤ) ∣ M → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (i : Fin d) (a : Fin (N - 1) → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (P : CoordPolynomial
      (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin N => wittLength N q t + 1)
    (γ : ℝ), P ∈ exactWeight p _ _ 1 γ → γ ≤ degreeProduct N q d t →
    (∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ rankBound2 N t) →
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (weightedHomogenizedWittFamily p (PrimeCoordinates.PrimeFieldClosure p)
          (wittLength N q t) N e)
          (ev (PrimeCoordinates.PrimeFieldClosure p) _ (matrixWittFamily p (PrimeCoordinates.PrimeFieldClosure p)
              (wittLength N q t) N (inverseMappedMatrix p N q d σ B i f)) P) ∈
        firstCoordinateWeightAtLeast p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t) N ((exponentScale N q t *
            ((∑ j, e j : ℕ) - 1 : ℝ) - logOffset2 N q) * relationDegree N q d t +
          (wittLength N q t + 1) * (rankBound2 N t + 1))) →
    energyWeightedEvaluation2 p N q d t (wittLength N q t + 1) i a P ∈
      (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {wittFrobeniusSubstitution p _
          (PrimeCoordinates.PrimeFieldClosure p) (X (VariableIndex2.squareInterp, i)) ^ relationDegree N q d t} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
              weightAtMost p _ _ 1 (relationMultiplierWeightBound N q d t)

def WeightedRelationSpaceMembership : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d → ∀ (p : ℕ) [Fact p.Prime], totalSize N q d t u < p →
  ∀ (R : Type) [CommRing R] (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N),
    shiftCoeff2 ≤ d → j₁ ≠ j₂ → ¬ (p : ℤ) ∣ M → ¬ (p : ℤ) ∣ M₀ → (∀ i f, (σ i (B f).det).coeff 0 ≠ 0) →
  ∀ (c : Fin d → Fin N → ℝ) (h' : ℝ), (∀ ρ i, -(2 * d * N : ℝ) ≤ c ρ i ∧ c ρ i ≤ 1) → 0 ≤ h' →
  ∃ (h : Fin d → MvPolynomial (Fin 2) (PrimeCoordinates.PrimeFieldClosure p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ importedOrder N q d t) ∧
    energyGProductLift p N q d t * binaryPolynomialProductLift p N q d t h ∈
      (multiIndexNullFiltration p N q d (rankBound2 N t) σ (wittLength N q t + 1) (totalSize N q d t u)
          (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂)
          (variableWeightBound N q d t c h') (slotHeightSeq N q d t u h') (shiftedSlotDegree N q d t u) 1 ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
          (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))) *
        weightAtMost p _ _ 1 (halfRelationWeightBound N q d t u)

def SpecializedRelationSpaceMembership : Prop :=
  ∀ (N q d t u : ℕ) (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] (σ : Fin d →
      (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (matrixIndex : Fin d → Fin q) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (x : RelationIndex2 N q d (rankBound2 N t)) (i : Fin d), 1 ≤ totalSize N q d t u →
    wittFrobeniusSubstitution p (fun _ : VariableIndex2 N q d (rankBound2 N t) × Fin d =>
        wittLength N q t + 1) (PrimeCoordinates.PrimeFieldClosure p)
            (map ((iterateFrobenius (PrimeCoordinates.PrimeFieldClosure p) p (wittLength N q t)).comp
                ((WittVector.constantCoeff).comp (σ i)))
              (rename (fun l => (l, i)) (presentationRelations N q d t R B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x))) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) (wittLength N q t + 1) (totalSize N q d t u)
        (specializedWittRelations p N q d t σ B matrixIndex M M₀ shiftCoeff2 j₁ j₂ (wittLength N q t + 1))

def WeightedRelationMembershipAssembly : Prop :=
  AuxiliaryPolynomialExistence3 → DerivativeVanishingOrderLoss → MatrixDerivativeWeightLoss → SignedMinorEliminationSpec →
      SpecializedRelationSpaceMembership → BoundedRelationProductMembership → DerivativeLossRelationMembership →
      WeightedRelationSpaceMembership

def RelationWeightBoundInequalities : Prop :=
  ∀ (N q d t u : ℕ), 2 ≤ N → 1 ≤ d →
    (d * (relationDegree N q d t + importedOrder N q d t) : ℕ) +
        4 * (degreeSeq N q d t u (d + 1) + slotDegreeBound N q d t u (d + 1) + importedOrder N q d t + 2) ≤
            halfRelationWeightBound N q d t u ∧
      2 * halfRelationWeightBound N q d t u ≤ totalSize N q d t u

def FinalNullMembershipAssembly : Prop := WeightedRelationSpaceMembership → FrobeniusMonomialNullMembership →
    RelationWeightBoundInequalities → SpecializedRelationSpaceMembership → MultiIndexFinalNullMembership

end ArithmeticCore.Roth2.Subspace2
