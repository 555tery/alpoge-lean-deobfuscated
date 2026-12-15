/- Reading edition
Defines orbit growth, new polynomial factors and local prime estimates used to reduce
eventual primitive prime bounds for projective dynamics to polynomial height inequalities.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs
public import P.Consequences.F.FirstHitPreimageGrowth
public import P.Consequences.F.FreshPreimageRootsAndCoprimeFactors

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module MvPolynomial StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

section Field

variable {F : Type} [Field F] {d : ℕ}

def ProjectiveMapHeightBound [NumberField F] (g : ℕ) (f : ProjectiveDynamics F d) : Prop :=
  d ≤ g ∧ ∀ e, BivariatePolynomialBound g (f.form e)

def IsNewSeparableFactor (f : ProjectiveDynamics F d) (β : F) (i : ℕ) (P : Polynomial F) : Prop :=
  P.Monic ∧ P.Separable ∧ P ∣ dehomogenize4 (f.preimageForm β i) ∧
    ∀ s < i, IsCoprime P (dehomogenize4 (f.preimageForm β s))

end Field

def EventualPrimitivePrimeBound (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F) (β : F), 2 ≤ d → ProjectiveMapHeightBound g f → ht β ≤ g →
    α ≠ 0 → ¬ f.isPreperiodic2 α → f.hasDistinctSecondPreimage β →
      ∀ n ≥ n₀, ∃ v, f.isPrimitiveDivisor α β n v

def EventualSimplePrimitivePrimeBound (F : Type) [Field F] [NumberField F] (g n₀ : ℕ) : Prop :=
  ∀ (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F) (β : F), 2 ≤ d → ProjectiveMapHeightBound g f → ht β ≤ g →
    α ≠ 0 → ¬ f.isPreperiodic2 α → f.hasInfiniteSimpleBackwardOrbit β →
      ∀ n ≥ n₀, ∃ v, f.isPrimitiveDivisor α β n v ∧ isSimpleTargetHit v β (f.iterateApply α n)

def FixedFieldPrimitivePrimeBound (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → EventualPrimitivePrimeBound F g (B g)

def FixedFieldSimplePrimitiveBound (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) : Prop :=
  ∀ g, finrank ℚ F ≤ g → EventualSimplePrimitivePrimeBound F g (B g)

def UniformOrbitPrimeBounds (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], NumberFieldBound g F →
    EventualPrimitivePrimeBound F g (B g) ∧ EventualSimplePrimitivePrimeBound F g (B g)

def IntegerOrbitPrimitivePrimeBound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (f : Polynomial ℤ) (α : ℤ), IntPolynomialBound g f → 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∀ n ≥ B g, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def orbitPrimeThreshold (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := growthIterate (jump2 (jump2 (uniformParameterBound A))) 9

def DehomogenizationHeightBound : Prop :=
  ∀ (g n : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F),
    P.IsHomogeneous n → BivariatePolynomialBound g P → PolynomialHeightBound g (dehomogenize4 P)

def BoundedHomogeneousBezoutIdentity (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d), 1 ≤ d →
    ProjectiveMapHeightBound g f → ∃ q : Fin 2 × Fin 2 → MvPolynomial (Fin 2) F,
      (∀ a, (q a).IsHomogeneous (d - 1) ∧ BivariatePolynomialBound (G g) (q a)) ∧
        ∀ k, ∑ j, q (k, j) * f.form j = X k ^ (d - 1 + d)

def HomogeneousBezoutReduction : Prop :=
  ∀ G G', Lift G G' → DehomogenizationHeightBound → BoundedDegreeBezoutSolutions G → BoundedHomogeneousBezoutIdentity G'

def ProjectiveHeightLowerBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d), 1 ≤ d →
    ProjectiveMapHeightBound g f → ∀ x : Fin 2 → F, d * normalizedProjectiveHeight x ≤ normalizedProjectiveHeight (f.apply x) + G g

def HeightLowerBoundFromBezout : Prop :=
  ∀ G G', Lift G G' → BivariateFamilyHeightBound → BoundedHomogeneousBezoutIdentity G → ProjectiveHeightLowerBound G'

def OrbitHeightGrowthBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F),
    finrank ℚ F ≤ g → 2 ≤ d → ProjectiveMapHeightBound g f → α ≠ 0 → ¬ f.isPreperiodic2 α → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, normalizedProjectiveHeight (f.iterateApply α m) ≤ normalizedProjectiveHeight (f.iterateApply α N) + N * G g ∧
        (G g ≤ N → (2 : ℝ) ^ (N - G g) ≤ normalizedProjectiveHeight (f.iterateApply α N))

def OrbitGrowthFromHeightAndCount : Prop := ∀ G G', Lift G G' → ProjectiveHeightLowerBound G → BoundedHeightCount2 G →
    OrbitHeightGrowthBound G'

def EarlierOrbitPrimeSupportBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : ℕ → Fin 2 → F) (β : F) (N : ℕ),
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      normalizedLogNormSum T ≤ ∑ m ∈ Finset.range N, normalizedProjectiveHeight (x m) + N * (ht β + 1) ∧
        ∀ v ∉ T, ∀ m < N, x m 0 ≠ β * x m 1 → ¬ IsValuationCloseTo v β (x m)

def LargePreimageLevelExists : Prop :=
  ∀ (P : Type) (Φ : P → P) (β : P), Function.Surjective Φ →
    (∀ y₁ y₂ y₃, FirstHitGrowth.HasAtMostOnePreimage Φ y₁ → FirstHitGrowth.HasAtMostOnePreimage Φ y₂ →
      FirstHitGrowth.HasAtMostOnePreimage Φ y₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ → False) →
    (∃ γ, Φ^[2] γ = β ∧ γ ≠ β) → ∀ D : ℕ, ∃ i ≤ D + 4, ∃ S : Finset P,
      (∀ p ∈ S, FirstHitGrowth.FirstHitOutsideOrbit Φ β i p) ∧ D ≤ S.card

def NewFactorDegreeFiveExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F), 2 ≤ d →
    f.hasDistinctSecondPreimage β → ∃ i ≤ 10, ∃ P : Polynomial F, 5 ≤ P.natDegree ∧ IsNewSeparableFactor f β i P

def NewFactorFromPreimageGrowth : Prop := LargePreimageLevelExists → NewFactorDegreeFiveExists

def NewProjectivePreimageAtEveryLevel : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F), 2 ≤ d →
    f.hasInfiniteSimpleBackwardOrbit β → ∀ i : ℕ, ∃ x : Fin 2 → AlgebraicClosure F, x ≠ 0 ∧
      f.isSimplePreimage β i x ∧ ∀ s < i, aeval x (f.preimageForm β s) ≠ 0

def EightAffinePreimagesExist : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F), 2 ≤ d →
    f.hasInfiniteSimpleBackwardOrbit β → ∃ i ≤ 8 * d + 12, ∃ s : Finset (AlgebraicClosure F),
      8 ≤ s.card ∧ ∀ a ∈ s, f.IsSimpleFreshPreimageRoot β i a

def EightPreimagesFromNewLevels : Prop := NewProjectivePreimageAtEveryLevel → EightAffinePreimagesExist

def CoprimeNewFactorFromPreimages : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F) (i : ℕ)
    (s : Finset (AlgebraicClosure F)), s.Nonempty → (∀ a ∈ s, f.IsSimpleFreshPreimageRoot β i a) →
      ∃ P Q : Polynomial F, s.card ≤ P.natDegree ∧ IsNewSeparableFactor f β i P ∧
        dehomogenize4 (f.preimageForm β i) = P * Q ∧ IsCoprime P Q

def DehomogenizedTargetNonzero : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F) (i : ℕ), 1 ≤ d →
    dehomogenize4 (f.preimageForm β i) ≠ 0

def DehomogenizedIterateHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F) (i : ℕ),
    ProjectiveMapHeightBound g f → ht β ≤ g → i ≤ g →
      PolynomialHeightBound (G g) (dehomogenize4 (f.preimageForm β i)) ∧ PolynomialHeightBound (G g) (dehomogenize4 (f.iterateForms i 1))

def IterateHeightFromSubstitution : Prop :=
  ∀ G G', IteratedLift 1 G G' → DehomogenizationHeightBound → BivariateSubstitutionBound G → DehomogenizedIterateHeightBound G'

def NewFactorPrimeTransfer (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F) (i : ℕ)
    (P : Polynomial F), 1 ≤ d → ProjectiveMapHeightBound g f → ht β ≤ g → i ≤ g → IsNewSeparableFactor f β i P →
      PolynomialHeightBound (G g) P ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)), normalizedLogNormSum S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          IsValuationCloseTo v β (f.apply^[i] ![a, 1]) ∧ ∀ s < i, ¬ IsValuationCloseTo v β (f.apply^[s] ![a, 1])

def NewFactorPrimeTransferReduction : Prop :=
  ∀ G G', Lift G G' → BoundedNonunitPrimeSupport → DehomogenizedTargetNonzero → DehomogenizedIterateHeightBound G →
      MonicDivisorHeightBound G →
    BoundedCoprimeBezout G → PolynomialQuotientHeightBound G → NewFactorPrimeTransfer G'

def SimplePrimeTransfer (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F) (i : ℕ)
    (P Q : Polynomial F), 1 ≤ d → ProjectiveMapHeightBound g f → ht β ≤ g → i ≤ g → P.Monic →
      dehomogenize4 (f.preimageForm β i) = P * Q → IsCoprime P Q →
      ∃ S : Finset (HeightOneSpectrum (𝓞 F)), normalizedLogNormSum S ≤ G g ∧
        ∀ v ∉ S, ∀ a : F, v.valuation F a ≤ 1 → v.valuation F (P.eval a) < 1 →
          (∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (P.eval a)) →
            isSimpleTargetHit v β (f.apply^[i] ![a, 1])

def SimplePrimeTransferReduction : Prop :=
  ∀ G G', Lift G G' → BoundedNonunitPrimeSupport → DehomogenizedTargetNonzero → DehomogenizedIterateHeightBound G →
      MonicDivisorHeightBound G →
    BoundedCoprimeBezout G → PolynomialQuotientHeightBound G → SimplePrimeTransfer G'

def PolynomialPrimeSumLowerBounds (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : Polynomial F), g₀ ≤ g → PolynomialHeightBound g P → P.Separable → ∀ x : F,
    P.eval x ≠ 0 → ((P.natDegree : ℝ) - 3) * ht x ≤ normalizedLogRadicalAtIntegralPlaces P x + G g ∧
      ((P.natDegree : ℝ) - 6) * ht x ≤ simpleZeroLogCount P x + G g

def PrimeSumBoundsFromPolynomialGap : Prop :=
  ∀ G G', Lift G G' → PolynomialEvaluationHeightBound3 → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    NumberFieldPolynomialGapBound F G g₀ → PolynomialPrimeSumLowerBounds F G' g₀

def PrimitivePrimeBoundReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → EarlierOrbitPrimeSupportBound → NewFactorDegreeFiveExists → OrbitHeightGrowthBound G →
    NewFactorPrimeTransfer G → ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      PolynomialPrimeSumLowerBounds F G g → EventualPrimitivePrimeBound F g (G' g)

def SimplePrimitivePrimeBoundReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → EarlierOrbitPrimeSupportBound → EightAffinePreimagesExist → CoprimeNewFactorFromPreimages →
    OrbitHeightGrowthBound G → NewFactorPrimeTransfer G → SimplePrimeTransfer G →
      ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
        PolynomialPrimeSumLowerBounds F G g → EventualSimplePrimitivePrimeBound F g (G' g)

def IntegerOrbitFromRationalDynamics : Prop :=
  ∀ B, RationalCastHeightComparison → FixedFieldPrimitivePrimeBound ℚ B → IntegerOrbitPrimitivePrimeBound B

end ArithmeticResults.HomogeneousMap
