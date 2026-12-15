/- Reading edition
Defines quantitative estimates for polynomial arithmetic, bounded-height points and prime
sums, together with reductions transferring gap bounds and preserving computability under
growth operations.
-/

module
public import P.Consequences.A.ArithmeticSizeBoundsAndGrowthEnvelopes

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module Polynomial StatementData ArithmeticCore.V.Vojta

def PolynomialEvaluationHeightBound3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (P : F[X]) (n : ℕ) (b : ℝ) (x : F), P.natDegree ≤ n →
    (∀ k, ht (P.coeff k) ≤ b) → ht (P.eval x) ≤ n * ht x + (n + 1) * (b + 1)

def RationalCastHeightComparison : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : ℚ) (g : ℕ),
    (RatHeightBound g q → ht (q : F) ≤ g) ∧ (ht (q : F) ≤ g → RatHeightBound (3 ^ g) q)

def RootHeightBound3 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (P : F[X])
    (n : ℕ) (b : ℝ) (ρ : L), P ≠ 0 → P.natDegree ≤ n → (∀ k, ht (P.coeff k) ≤ b) →
      aeval ρ P = 0 → ht ρ ≤ 2 * (n + 1) * b + 1

def BoundedNonunitPrimeSupport : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (Y : Finset F) (b : ℝ), (∀ y ∈ Y, ht y ≤ b) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), normalizedLogNormSum S ≤ 2 * Y.card * b ∧
      ∀ v ∉ S, ∀ y ∈ Y, y ≠ 0 → v.valuation F y = 1

def LinearSystemSolutionHeightBound2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ]
    (M : Matrix ι κ F) (c : ι → F) (b : ℝ), 0 ≤ b → (∀ i j, ht (M i j) ≤ b) →
      (∀ i, ht (c i) ≤ b) → (∃ x, M.mulVec x = c) → ∃ x, M.mulVec x = c ∧
        ∀ j, ht (x j) ≤ (8 * ((Fintype.card κ : ℝ) + 1)) ^ Fintype.card ι * (b + 1)

def RootProductCoefficientHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Multiset F) (b : ℝ), 0 ≤ b → (∀ r ∈ s, ht r ≤ b) →
    ∀ k, ht ((s.map fun r => X - C r).prod.coeff k) ≤ 2 ^ s.card * (b + 1)

def BivariateFamilyHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι]
    (p : ι → MvPolynomial (Fin 2) F) (n : ℕ) (b : ℝ), 0 ≤ b → (∀ j, (p j).totalDegree ≤ n) →
      (∀ j m, ht ((p j).coeff m) ≤ b) → Real.log (max (Height.mulHeightBound p) 1) ≤
        finrank ℚ F * (((n : ℝ) + 1) ^ 2 * (1 + Fintype.card ι * b))

def BoundedDegreeBezoutSolutions (G : ℕ → ℕ) : Prop :=
  ∀ (g k : ℕ) (F : Type) [Field F] [NumberField F] (A B D : F[X]), k ≤ g → PolynomialHeightBound g A →
    PolynomialHeightBound g B → PolynomialHeightBound g D →
    (∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ u * A + v * B = D) →
      ∃ u v : F[X], u.natDegree ≤ k ∧ v.natDegree ≤ k ∧ PolynomialHeightBound (G g) u ∧
        PolynomialHeightBound (G g) v ∧ u * A + v * B = D

def BezoutFromLinearSystems : Prop := ∀ G G', Lift G G' → LinearSystemSolutionHeightBound2 → BoundedDegreeBezoutSolutions G'

def BoundedCoprimeBezout (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A B : F[X]), PolynomialHeightBound g A →
    PolynomialHeightBound g B → IsCoprime A B →
      ∃ u v : F[X], PolynomialHeightBound (G g) u ∧ PolynomialHeightBound (G g) v ∧ u * A + v * B = 1

def PolynomialQuotientHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (A q : F[X]), A ≠ 0 → PolynomialHeightBound g A →
    PolynomialHeightBound g (A * q) → PolynomialHeightBound (G g) q

def BezoutAndQuotientReduction : Prop :=
  ∀ G G', Lift G G' → BoundedDegreeBezoutSolutions G → BoundedCoprimeBezout G' ∧ PolynomialQuotientHeightBound G'

def MonicDivisorHeightBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P Q : F[X]), P ≠ 0 → PolynomialHeightBound g P →
    Q.Monic → Q ∣ P → PolynomialHeightBound (G g) Q

def MonicDivisorHeightReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → RootProductCoefficientHeightBound → MonicDivisorHeightBound G'

def BoundedIntegralMinpolyMultiple (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (α : F), finrank ℚ F ≤ g → ht α ≤ g →
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ IntPolynomialBound (G g) f ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α

def IntegralMinpolyMultipleLift : Prop := ∀ G G', Lift G G' → BoundedIntegralMinpolyMultiple G'

def BoundedSeparableIntegerMultiple (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : F[X]), finrank ℚ F ≤ g →
    PolynomialHeightBound g P → P.Separable → ∃ f : ℤ[X], IntPolynomialBound (G g) f ∧
      (f.map (Int.castRingHom ℚ)).Separable ∧ P ∣ f.map (Int.castRingHom F)

def SeparableIntegerMultipleReduction : Prop :=
  ∀ G G', Lift G G' → RootHeightBound3 → BoundedIntegralMinpolyMultiple G → BoundedSeparableIntegerMultiple G'

def BoundedHeightCount2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    {x : F | ht x ≤ g}.encard ≤ G g

def BoundedHeightCountReduction : Prop := ∀ G G', Lift G G' → BoundedIntegralMinpolyMultiple G → BoundedHeightCount2 G'

def BivariateSubstitutionBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (P : MvPolynomial (Fin 2) F)
    (Q : Fin 2 → MvPolynomial (Fin 2) F), BivariatePolynomialBound g P → (∀ i, BivariatePolynomialBound g (Q i)) →
      BivariatePolynomialBound (G g) (MvPolynomial.bind₁ Q P)

def BivariateSubstitutionLift : Prop := ∀ G G', Lift G G' → BivariateSubstitutionBound G'

def RationalCurveZeroExceptionalBound (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (Q : MvPolynomial (Fin 2) ℚ), Q ≠ 0 → Q.totalDegree ≤ g →
    (∀ m, RatHeightBound g (Q.coeff m)) → ∀ t : Fin 2 → ℚ, MvPolynomial.eval t Q = 0 →
      Exceptional2 (G g) t

def RationalCurveExceptionalLift : Prop := ∀ G G', Lift G G' → RationalCurveZeroExceptionalBound G'

def NumberFieldPolynomialGapBound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (P : F[X]), g₀ ≤ g → PolynomialHeightBound g P → P.Separable → ∀ x : F, P.eval x ≠ 0 →
    ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ polynomialPrimeSum P x + G g

def PolynomialGapFromIntegerGap : Prop :=
  ∀ G G', Lift G G' → PolynomialEvaluationHeightBound3 → RootHeightBound3 → BoundedSeparableIntegerMultiple G →
      PolynomialQuotientHeightBound G →
    ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ), finrank ℚ F ≤ g₀ → UniformFixedFieldGapBound F G g₀ →
      NumberFieldPolynomialGapBound F G' g₀

def FiniteRootSetGapBound (F : Type) [Field F] [NumberField F] (G : ℕ → ℕ) (g₀ : ℕ) : Prop :=
  ∀ (g : ℕ) (R : Finset F), g₀ ≤ g → R.card ≤ g → (∀ ρ ∈ R, ht ρ ≤ g) → ∀ x ∉ R,
    ((R.card : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ rootSetPrimeSum R x + G g

def RootSetGapFromPolynomialGap : Prop :=
  ∀ G G', Lift G G' → RootProductCoefficientHeightBound → ∀ (F : Type) [Field F] [NumberField F] (g₀ : ℕ),
    NumberFieldPolynomialGapBound F G g₀ → FiniteRootSetGapBound F G' g₀

def EnvelopePreservesComputability : Prop :=
  ∀ A : ℕ → ℕ → ℕ → ℕ → ℕ,
    (Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.1 p.2.1 p.2.2.1 p.2.2.2) → Computable (uniformParameterBound A)

def JumpsPreserveComputability : Prop :=
  ∀ G : ℕ → ℕ, Computable G → (∀ k, Computable (growthIterate G k)) ∧ Computable (jump2 G)

end ArithmeticResults.HomogeneousMap
