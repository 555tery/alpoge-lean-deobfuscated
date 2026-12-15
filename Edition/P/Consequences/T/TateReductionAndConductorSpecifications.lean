/- Reading edition
Defines propositions linking p-adic coordinate changes, Tate form existence and
uniqueness, conductor formulas, and the parametrization of rational curve classes by
primitive integral pairs.
-/

module
public import P.Consequences.C.ConductorCountingStatementsAndTateModels

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open ArithmeticResults.DiscriminantCounting WeierstrassCurve

def IsStrictChange {p : ℕ} [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) : Prop :=
  ∃ r s t : ℤ_[p], W' = (⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W

def QuadraticRepeatedRootModP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]), ¬ (p : ℤ_[p]) ∣ a → (p : ℤ_[p]) ∣ b ^ 2 - 4 * a * c →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 2 * a * x + b ∧ (p : ℤ_[p]) ∣ a * x ^ 2 + b * x + c

def CubicRepeatedRootModP : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b c : ℤ_[p]),
    (p : ℤ_[p]) ∣ a ^ 2 * b ^ 2 - 4 * b ^ 3 - 4 * a ^ 3 * c + 18 * a * b * c - 27 * c ^ 2 →
    ∃ x : ℤ_[p], (p : ℤ_[p]) ∣ 3 * x ^ 2 + 2 * a * x + b ∧
      (p : ℤ_[p]) ∣ x ^ 3 + a * x ^ 2 + b * x + c

def CuspNormalization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), (p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ →
    ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧ HasCuspAtOrigin2 W'

def CuspCoefficientOrderImprovement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), HasCuspAtOrigin2 W →
    (p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
    ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧ HasCoefficientOrders2 W' 1 1 2 2 3

def CubicAndQuadraticOrderImprovements : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]),
    (HasCoefficientOrders2 W 1 1 2 2 3 → (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W →
      ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧ HasCoefficientOrders2 W' 1 1 2 3 4) ∧
    (HasCoefficientOrders2 W 1 2 2 3 4 → (p : ℤ_[p]) ^ 5 ∣ W.b₆ →
      ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧ HasCoefficientOrders2 W' 1 2 3 3 5)

def OrderImprovementsFromRepeatedRoots : Prop := QuadraticRepeatedRootModP → CubicRepeatedRootModP → CubicAndQuadraticOrderImprovements

def StarOrderSuccessor : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders2 W n →
    ¬ SatisfiesStarCondition2 W n →
    ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧ HasStarOrders2 W' (n + 1)

def StarSuccessorFromQuadraticRoot : Prop := QuadraticRepeatedRootModP → StarOrderSuccessor

def StarInvariantBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → HasStarOrders2 W n →
    (p : ℤ_[p]) ^ (n + 6) ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ W.c₄ ∧ (p ≠ 2 → ¬ (p : ℤ_[p]) ^ 3 ∣ W.c₄)

def TateFormOrScalable : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]), W.Δ ≠ 0 →
    ∃ W' : WeierstrassCurve ℤ_[p], IsStrictChange W W' ∧
      ((∃ κ, IsTateForm2 W' κ) ∨ HasCoefficientOrders2 W' 1 2 3 4 6)

def TateDichotomyFromReductionSteps : Prop := CuspNormalization → CuspCoefficientOrderImprovement →
    CubicAndQuadraticOrderImprovements → StarOrderSuccessor → StarInvariantBounds → TateFormOrScalable

def TateExistenceFromDichotomy : Prop := TateFormOrScalable → TateModelExistence

def CuspTestPreservation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), IsStrictChange W W' →
    HasCuspAtOrigin2 W → HasCuspAtOrigin2 W' →
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 2 ∣ W'.a₆) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W'.b₈) ∧
    ((p : ℤ_[p]) ^ 2 ∣ W.a₆ → (p : ℤ_[p]) ^ 3 ∣ W.b₈ → (p : ℤ_[p]) ^ 3 ∣ W.b₆ →
      (p : ℤ_[p]) ^ 3 ∣ W'.b₆)

def CubicDiscAndA2Preservation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), IsStrictChange W W' →
    (HasCoefficientOrders2 W 1 1 2 2 3 → HasCoefficientOrders2 W' 1 1 2 2 3 →
      (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W → (p : ℤ_[p]) ^ 7 ∣ cubicDisc2 W') ∧
    (HasCoefficientOrders2 W 1 1 2 3 4 → HasCoefficientOrders2 W' 1 1 2 3 4 →
      (p : ℤ_[p]) ^ 2 ∣ W.a₂ → (p : ℤ_[p]) ^ 2 ∣ W'.a₂)

def LateAdditiveTestPreservation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]), IsStrictChange W W' →
    (HasCoefficientOrders2 W 1 2 2 3 4 → HasCoefficientOrders2 W' 1 2 2 3 4 →
      (p : ℤ_[p]) ^ 5 ∣ W.b₆ → (p : ℤ_[p]) ^ 5 ∣ W'.b₆) ∧
    (HasCoefficientOrders2 W 1 2 3 3 5 → HasCoefficientOrders2 W' 1 2 3 3 5 →
      (p : ℤ_[p]) ^ 4 ∣ W.a₄ → (p : ℤ_[p]) ^ 4 ∣ W'.a₄) ∧
    (HasCoefficientOrders2 W 1 2 3 4 5 → HasCoefficientOrders2 W' 1 2 3 4 5 →
      (p : ℤ_[p]) ^ 6 ∣ W.a₆ → (p : ℤ_[p]) ^ 6 ∣ W'.a₆)

def StarConditionPreservation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (n : ℕ), IsStrictChange W W' → 1 ≤ n →
    HasStarOrders2 W n → HasStarOrders2 W' n → SatisfiesStarCondition2 W n → SatisfiesStarCondition2 W' n

def StrictChangeTateRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2),
    IsStrictChange W W' → IsTateForm2 W κ →
    (∀ κ' : KodairaSymbol2, IsTateForm2 W' κ' → κ = κ') ∧ ¬ HasCoefficientOrders2 W' 1 2 3 4 6

def TateRigidityFromTestPreservation : Prop :=
  CuspTestPreservation → CubicDiscAndA2Preservation → LateAdditiveTestPreservation → StarConditionPreservation → StrictChangeTateRigidity

def TateUniquenessFromRigidity : Prop := StrictChangeTateRigidity → TateModelInvariantUniqueness

def TateComponentCountBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2), W.Δ ≠ 0 →
    IsTateForm2 W κ → κ.componentCount2 ≤ W.Δ.valuation + 1

def ComponentCountBoundFromStarBounds : Prop := StarInvariantBounds → TateComponentCountBound

def OggConclusionFromTateBounds : Prop := TateModelInvariantUniqueness → TateComponentCountBound → TateConductorComponentFormula

def TateFormCongruenceStability : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W W' : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2) (T : ℕ), 7 ≤ T →
    (∀ n, κ = .importedTypeIStar n → n + 5 ≤ T) → W'.a₁ = W.a₁ → W'.a₂ = W.a₂ → W'.a₃ = W.a₃ →
    (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ → (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ → W'.Δ ≠ 0 →
    W'.Δ.valuation = W.Δ.valuation → W.Δ ≠ 0 → IsTateForm2 W κ → IsTateForm2 W' κ

def ShortModelCongruenceTransfer : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A B : ℤ) (W : WeierstrassCurve ℤ_[p]), discriminantForm A B ≠ 0 →
    IsModelOf2 W ((shortWeierstrassCurve A B).baseChange ℚ_[p]) →
    W.Δ ≠ 0 ∧
    (padicValInt p (16 * discriminantForm A B) < W.Δ.valuation → 48 * (p : ℤ_[p]) ^ 4 ∣ W.c₄) ∧
    ∀ (A' B' : ℤ) (M T : ℕ), A ≡ A' [ZMOD (p : ℤ) ^ M] → B ≡ B' [ZMOD (p : ℤ) ^ M] →
      2 * T + padicValInt p (16 * discriminantForm A B) ≤ 2 * M + W.Δ.valuation →
      3 * T + 6 + padicValInt p (16 * discriminantForm A B) ≤ 3 * M + W.Δ.valuation →
      ∃ W' : WeierstrassCurve ℤ_[p], IsModelOf2 W' ((shortWeierstrassCurve A' B').baseChange ℚ_[p]) ∧
        W'.a₁ = W.a₁ ∧ W'.a₂ = W.a₂ ∧ W'.a₃ = W.a₃ ∧ (p : ℤ_[p]) ^ T ∣ W'.a₄ - W.a₄ ∧
        (p : ℤ_[p]) ^ T ∣ W'.a₆ - W.a₆ ∧
        W'.Δ * (discriminantForm A B : ℤ_[p]) = W.Δ * (discriminantForm A' B' : ℤ_[p])

def SmallPrimeStabilityFromModelTransfer : Prop :=
  ShortModelCongruenceTransfer → TateFormCongruenceStability → StarInvariantBounds → IsStableAtTwoAndThree shortLocalConductorExponent

def LargePrimeTateInvariantFormulas : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2),
    W.Δ ≠ 0 → IsTateForm2 W κ → ¬ ((p : ℤ_[p]) ^ 4 ∣ W.c₄ ∧ (p : ℤ_[p]) ^ 12 ∣ W.Δ) ∧
    (¬ (p : ℤ_[p]) ∣ W.Δ → κ.componentCount2 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → ¬ (p : ℤ_[p]) ∣ W.c₄ → 1 + κ.componentCount2 = W.Δ.valuation + 1) ∧
    ((p : ℤ_[p]) ∣ W.Δ → (p : ℤ_[p]) ∣ W.c₄ → 2 + κ.componentCount2 = W.Δ.valuation + 1)

def ExceptionalAdditiveInvariants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (κ : KodairaSymbol2),
    (∀ n, κ ≠ .importedTypeI n) → (∀ n, κ ≠ .importedTypeIStar (n + 1)) → W.Δ ≠ 0 → IsTateForm2 W κ →
    (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = κ.componentCount2 + 1

def PositiveStarExactInvariants : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (W : WeierstrassCurve ℤ_[p]) (n : ℕ), 1 ≤ n → W.Δ ≠ 0 →
    HasStarOrders2 W n → SatisfiesStarCondition2 W n → (p : ℤ_[p]) ∣ W.c₄ ∧ W.Δ.valuation = n + 6

def TateFormulasFromAdditiveCases : Prop := ExceptionalAdditiveInvariants → PositiveStarExactInvariants →
    StarInvariantBounds → LargePrimeTateInvariantFormulas

def LargePrimeConductorExponentFormula : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A B : ℤ, IsLocallyFourthSixthPrimitive p A B → discriminantForm A B ≠ 0 →
    shortLocalConductorExponent p A B = largePrimeConductorExponent p A B

def ExponentFormulaFromTateForms : Prop := TateModelExistence → LargePrimeTateInvariantFormulas → LargePrimeConductorExponentFormula

def ConductorFromLargePrimeExponents : Prop := LargePrimeConductorExponentFormula → PrimitiveShortConductorFormula

def ConductorVariableChangeInvariance : Prop :=
  ∀ (C : VariableChange ℚ) (E : WeierstrassCurve ℚ), importedConductor (C • E) = importedConductor E

def PrimitiveShortModelExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∃ A B : ℤ, IsMinimalPair A B ∧ discriminantForm A B ≠ 0 ∧
    rationalCurveClass (shortWeierstrassCurve A B) = rationalCurveClass E

def PrimitiveShortModelUniqueness : Prop :=
  ∀ A B A' B' : ℤ, IsMinimalPair A B → IsMinimalPair A' B' →
    rationalCurveClass (shortWeierstrassCurve A B) = rationalCurveClass (shortWeierstrassCurve A' B') → A = A' ∧ B = B'

def ConductorBoundedClassBijection : Prop :=
  ∀ X : ℝ, Set.BijOn (fun q : ℤ × ℤ => rationalCurveClass (shortWeierstrassCurve q.1 q.2))
    (modelsOfConductorAtMost shortLocalConductorExponent X) (classesOfConductorAtMost X)

def ClassBijectionFromPrimitiveModels : Prop :=
  PrimitiveShortModelExistence → PrimitiveShortModelUniqueness → ConductorVariableChangeInvariance → PrimitiveShortConductorFormula →
    ConductorBoundedClassBijection

end ArithmeticResults.ConductorCount2
