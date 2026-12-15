/- Reading edition
Defines numerical parameters and formulates the stage estimates, relation bounds, Witt
factorization, and nonvanishing conditions sufficient for the squarefree form height
statement.
-/

module
public import P.Arithmetic.S.SquarefreeFormFactorizationStatements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ArithmeticCore.HeightElimination

def exponentR2 (q t : ℕ) : ℕ := 6 * q * (t + 1)
def auxiliaryLength (s q t : ℕ) : ℕ := 6 * (t + 1) * (q + 1) * (s + 1)
def requiredInstanceSize (s m κ d q t : ℕ) : ℕ := annihilatingPolynomialDegreeBound d q (exponentR2 q t) s (auxiliaryLength s q t) m κ
def parameterBound4 (cF : ℕ → ℕ → ℕ → ℕ) (s m d q t J₀ Q : ℕ) : ℕ :=
  (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d + 2 * Q + 1) * cF d q (exponentR2 q t) + J₀ + Q + 1

def normalizedConstraintWeight (q r : ℕ) (h o A J : ℝ) (w : Constraint r → ℝ) (x : Constraint r) : ℝ :=
  if x = Constraint.denominatorVar ∨ x = Constraint.numeratorVar then (h + o) / J
  else if x = Constraint.beta then (q * h - A + o) / (r * J)
  else if x = Constraint.normalize_with_positions then (A + o) / J else w x

def heightScale2 (d q m : ℕ) (h : ℝ) : ℝ := 10 * d * (2 * numeratorPower q m + 9 * d * q) * h

def InitialStageWeightBound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A N : ℝ) (w : Constraint (exponentR2 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o →
    (3 * initialNumeratorDegree q s (auxiliaryLength s q t) m + 8 * d) * o ≤ h → 0 ≤ A → A ≤ q * h + o → N ≤ (q - 2 - 1 / (t + 1 : ℝ)) * h →
    0 ≤ stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) 0 ∧
    stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) 0 +
        1 / (requiredInstanceSize s m κ d q t : ℝ) ≤
      initialVanishingOrder s (auxiliaryLength s q t) m *
        (d * (numeratorPower q m * (h - o) + (1 - 2 / (exponentR2 q t : ℝ)) * A - N - o) / heightScale2 d q m h)

def PositiveStageWeightBound : Prop :=
  ∀ (d q t s m κ : ℕ) (h o A : ℝ) (w : Constraint (exponentR2 q t) → ℝ), 1 ≤ d → 3 ≤ q → 0 < h → 0 ≤ o → 8 * d * o ≤ h →
    0 ≤ A → A ≤ q * h + o → ∀ j, 1 ≤ j → j ≤ d →
      0 ≤ stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) j ∧
      stageThreshold d q (exponentR2 q t) s (auxiliaryLength s q t) m κ (normalizedConstraintWeight q (exponentR2 q t) h o A (heightScale2 d q m h) w) j +
          1 / (requiredInstanceSize s m κ d q t : ℝ) ≤
        stageVanishingOrder d q s (auxiliaryLength s q t) m κ j * (d * (h - o) / heightScale2 d q m h)

def InstanceSizeBounds : Prop :=
  ∀ s m κ d q t : ℕ, 1 ≤ d → 3 ≤ q →
    (∀ j ≤ d, stageVanishingOrder d q s (auxiliaryLength s q t) m κ j ≤ requiredInstanceSize s m κ d q t) ∧
    Fintype.card (Constraint (exponentR2 q t)) ≤ requiredInstanceSize s m κ d q t ∧ 5 ≤ requiredInstanceSize s m κ d q t ∧ d + 1 ≤ requiredInstanceSize s m κ d q t ∧
    m + 1 ≤ requiredInstanceSize s m κ d q t ∧ q + (exponentR2 q t) ^ 4 + numeratorPower q m + 1 ≤ requiredInstanceSize s m κ d q t ∧
    2 ≤ exponentR2 q t ∧ 5 * s + 2 ≤ auxiliaryLength s q t ∧
    10 * d * (2 * numeratorPower q m + 9 * d * q) ≤ requiredInstanceSize s m κ d q t

def ConstraintPolynomialDegreeBound : Prop :=
  ∀ (R : Type) [CommRing R] (q r K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R), 2 ≤ r → G.IsHomogeneous q →
    ∀ i, (constraintPolynomial R r K' G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K' + 1

def RelationCoeffLogHouseBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r K' : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (o : ℝ),
    2 ≤ r → 0 ≤ o → (∀ c, logHouse (G.coeff c) ≤ o) → r * integerLogHeight s₀ ≤ o → integerLogHeight n₀ ≤ o → integerLogHeight M ≤ o →
    ∀ i c, logHouse ((constraintPolynomial (𝓞 F) r K' G s₀ n₀ M i).coeff c) ≤ 2 * o

def WittRelationEvaluationIdentity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q r m K' : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p K)) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (L : WittSplittingData p K d q),
    (∀ i, L.tripleForm i = map (σ i) G) → (∀ i, L.coeffs3 i = ![(s₀ : WittVector p K), n₀, M]) →
    (fun x : Fin 5 × Fin d => eval₂ ((WittVector.map (C : K →+* CoordPolynomial K (constraintDepth d r m))).comp (σ x.2))
        (fun y => wittVariables p (constraintDepth d r m) K (y, x.2)) (constraintPolynomial (𝓞 F) r K' G s₀ n₀ M x.1)) =
      wittRelationFamily3 p K d r m (L.differenceChartEquations r K')

def WittFamilyFromSplitting : Prop :=
  WittFormSplitting → ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d q : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
    ∀ (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : ℤ) (Δ resultant4 : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q →
      G.IsHomogeneous q → Δ = evalBinaryForm G 0 1 * resultant4 →
      u * dehomogenizeAtFirstOne G + w * Polynomial.derivative (dehomogenizeAtFirstOne G) = Polynomial.C resultant4 →
      ¬ (p : ℤ) ∣ s₀ * n₀ * M * Algebra.norm ℤ Δ →
      ∃ L : WittSplittingData p (PrimeCoordinates.PrimeFieldClosure p) d q, (∀ i, L.tripleForm i = map (σ i) G) ∧
        ∀ i, L.coeffs3 i = ![(s₀ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)), n₀, M]

def FrobeniusNumeratorNonvanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (d r m : ℕ)
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (z : Constraint r → 𝓞 F) (e : Fin d → ℕ),
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
    ¬ (p : ℤ) ∣ Algebra.norm ℤ (z Constraint.denominatorVar) →
    ev (PrimeCoordinates.PrimeFieldClosure p) (constraintDepth d r m) (fun x => σ x.2 (z x.1))
      (wittFrobeniusSubstitution p (constraintDepth d r m) (PrimeCoordinates.PrimeFieldClosure p) (∏ i, X (Constraint.denominatorVar, i) ^ e i)) ≠ 0

def HeightBoundReduction : Prop :=
  ∀ cF : ℕ → ℕ → ℕ → ℕ, IntegralTupleConstruction cF → nullMembershipStatement → WittFormSplitting → ∀ s m κ d q t J₀ Q : ℕ, 1 ≤ d → 3 ≤ q →
    rootAuxiliaryPolynomialExists q s (auxiliaryLength s q t) m κ →
    NumberFieldPrimeSelectionBound d (Constraint (exponentR2 q t)) (Fin 5) (m + 1) (d + 1) (requiredInstanceSize s m κ d q t) J₀ Q →
    squarefreeFormHeightBound d q (1 / (t + 1)) (parameterBound4 cF s m d q t J₀ Q)

def MainHeightFromAuxiliaryBounds : Prop :=
  InitialStageWeightBound → PositiveStageWeightBound → InstanceSizeBounds → ConstraintPolynomialDegreeBound → RelationCoeffLogHouseBound → WittRelationEvaluationIdentity → WittFamilyFromSplitting → FrobeniusNumeratorNonvanishing → HeightBoundReduction

end ArithmeticCore.Gadget
