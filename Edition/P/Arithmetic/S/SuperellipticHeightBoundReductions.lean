/- Reading edition
Defines a reduction from number field abc inequalities to superelliptic point height
bounds using radical estimates, controlled field extensions and separate square, cube and
higher-power cases.
-/

module
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.WittRelations2
open NumberField IsDedekindDomain Module Polynomial StatementData

section
variable {F : Type} [Field F] [NumberField F]

def coefficientHeightSum4 (f : F[X]) : ℝ := ∑ i ∈ f.support, ht (f.coeff i)

variable (F) in
def normalizedLogDiscriminant2 : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def Good {ι : Type} (b : ι → F) (v : HeightOneSpectrum (𝓞 F)) : Prop := ∀ i, v.valuation F (b i) = 1

def normalizedBadPrimeLogSum {ι : Type} (b : ι → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ¬ Good b v), Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def GoodPlacePowerConditions {ι κ : Type} (b : ι → F) (n : ℕ) (α : κ → F) (x : F) : Prop :=
  ∀ v, Good b v → v.valuation F 6 = 1 ∧ (∀ i j, i ≠ j → v.valuation F (α i - α j) = 1) ∧
    ∀ i, v.valuation F (x - α i) < 1 → ∃ w : F, v.valuation F (x - α i) = v.valuation F w ^ n
end

def Hyperbolic2 (N m : ℕ) : Prop := N = 2 ∧ 5 ≤ m ∨ N = 3 ∧ 4 ≤ m ∨ 4 ≤ N ∧ 3 ≤ m

def SuperellipticHeightBoundAt2 (m d : ℕ) (C : ℝ) : Prop := ∀ N, Hyperbolic2 N m →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], Squarefree f → f.natDegree = m →
    ∀ x y : F, y ^ N = f.eval x → ht x ≤ 17 * normalizedLogDiscriminant2 F + 200 * m ^ 2 * (coefficientHeightSum4 f + 1) + C

def GridBoundary : Prop := ∀ m d, ∃ C, SuperellipticHeightBoundAt2 m d C
def ComputableSuperellipticHeightBound : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ m d, SuperellipticHeightBoundAt2 m d (C m d)

def SharpInequalityUpToDegree (D : ℕ) (ε C : ℝ) : Prop := 0 ≤ ε ∧ 0 ≤ C ∧ ∀ d ≤ D, SharpInequalityAt2 d ε C

def FivePointSquareHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 5 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → GoodPlacePowerConditions b 2 α x → SharpInequalityUpToDegree (16 * finrank ℚ F) ε C →
    (1 - 3 * ε) * ht x ≤ 16 * (1 + ε) * (normalizedBadPrimeLogSum b + normalizedLogDiscriminant2 F + 3) + 16 * C + 3 * ∑ i, ht (α i) + 10

def FourPointCubeHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 4 → F) (x : F)
  (ε C : ℝ), (∀ i, b i ≠ 0) → Function.Injective α → GoodPlacePowerConditions b 3 α x → SharpInequalityUpToDegree (54 * finrank ℚ F) ε C →
    (2 - ε) * ht x ≤ 9 * (1 + ε) * (normalizedBadPrimeLogSum b + normalizedLogDiscriminant2 F + 5) + 9 * C + 6 * ∑ i, ht (α i) + 30

def ThreePointPowerHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (α : Fin 3 → F) (x : F)
  (n : ℕ) (ε C : ℝ), 0 < n → (∀ i, b i ≠ 0) → Function.Injective α → GoodPlacePowerConditions b n α x →
    SharpInequalityUpToDegree (finrank ℚ F) ε C →
    (1 - 3 * (1 + ε) / n) * ht x ≤ (1 + ε) * (normalizedBadPrimeLogSum b + normalizedLogDiscriminant2 F + 1) + C + 3 * ∑ i, ht (α i) + 10

def SuperellipticBoundFromSharpInequality : Prop := ∀ (m d : ℕ) (C : ℝ), SharpInequalityUpToDegree (54 * m.factorial * d) (1 / 67) C → SuperellipticHeightBoundAt2 m d (17 * C)

def AbsoluteHeightProperties : Prop :=
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (x : F),
    ht (algebraMap F L x) = ht x) ∧
  ∀ (F : Type) [Field F] [NumberField F] (x y : F) (n : ℕ), 0 ≤ ht x ∧ ht x⁻¹ = ht x ∧ ht (-x) = ht x ∧
    ht (x ^ n) = n * ht x ∧ ht (x * y) ≤ ht x + ht y ∧ ht (x + y) ≤ ht x + ht y + Real.log 2 ∧ ht (n : F) = Real.log n

def DifferentDerivativeValuation : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (θ : L)
  (G : F[X]) (P : HeightOneSpectrum (𝓞 L)), IntermediateField.adjoin F {θ} = ⊤ → G.Monic → aeval θ G = 0 →
    (∀ i, P.valuation L (algebraMap F L (G.coeff i)) ≤ 1) →
    ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), P.valuation L (δ : L) = P.valuation L (aeval θ (derivative G))

def LogDiscriminantBoundFromDifferent : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (k : HeightOneSpectrum (𝓞 L) →₀ ℤ),
    (∀ P, ∃ δ ∈ differentIdeal (𝓞 F) (𝓞 L), WithZero.exp (-k P) ≤ P.valuation L (δ : L)) →
    normalizedLogDiscriminant2 L ≤ normalizedLogDiscriminant2 F + (k.sum fun P j => j * Real.log (Ideal.absNorm P.asIdeal)) / finrank ℚ L

def SingleRadicalExtensionBound : Prop := ∀ (F L ι : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [Finite ι]
  (b : ι → F) (n : ℕ) (z : F) (β : L), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → z ≠ 0 → β ^ n = algebraMap F L z →
    IntermediateField.adjoin F {β} = ⊤ → (∀ v, Good b v → ∃ w : F, v.valuation F z = v.valuation F w ^ n) →
    normalizedBadPrimeLogSum (algebraMap F L ∘ b) + normalizedLogDiscriminant2 L ≤ normalizedBadPrimeLogSum b + normalizedLogDiscriminant2 F + Real.log n
def RadicalBoundFromDifferent : Prop := DifferentDerivativeValuation → LogDiscriminantBoundFromDifferent → SingleRadicalExtensionBound

def SimultaneousRadicalExtensionBound : Prop := ∀ (k : ℕ) (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (n : ℕ)
  (z : Fin k → F), n = 2 ∨ n = 3 → (∀ i, b i ≠ 0) → (∀ j, z j ≠ 0) →
    (∀ j v, Good b v → ∃ w : F, v.valuation F (z j) = v.valuation F w ^ n) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (r : Fin k → L),
      finrank ℚ L ≤ n ^ k * finrank ℚ F ∧ (∀ j, r j ^ n = algebraMap F L (z j)) ∧
      normalizedBadPrimeLogSum (algebraMap F L ∘ b) + normalizedLogDiscriminant2 L ≤ normalizedBadPrimeLogSum b + normalizedLogDiscriminant2 F + k * Real.log n
def SimultaneousFromSingleRadical : Prop := SingleRadicalExtensionBound → SimultaneousRadicalExtensionBound

def PowerConditionsUnderExtension : Prop := ∀ (F L ι κ : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (b : ι → F) (n : ℕ) (α : κ → F) (x : F), GoodPlacePowerConditions b n α x →
    GoodPlacePowerConditions (algebraMap F L ∘ b) n (algebraMap F L ∘ α) (algebraMap F L x)

def HasMinMultiplicityAtZeroOneInfinity {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (k : ℕ) (u : F) : Prop :=
  ∀ y, y = u ∨ y = u - 1 ∨ y = u⁻¹ → v y < 1 → v y ≤ WithZero.exp (-k : ℤ)

def RadicalBoundFromLocalOrders : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Finite ι] (b : ι → F) (k : ℕ) (u : F), 0 < k →
  (∀ i, b i ≠ 0) → u ≠ 0 → u ≠ 1 → (∀ v, Good b v → HasMinMultiplicityAtZeroOneInfinity (v.valuation F) k u) →
    logarithmicRadical2 u ≤ normalizedBadPrimeLogSum b + (3 * ht u + Real.log 2) / k

def SquareCrossRatioLocalOrder : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (r : Fin 4 → F),
  v 2 = 1 → (∀ i j, i ≠ j → v (r i ^ 2 - r j ^ 2) = 1) →
    HasMinMultiplicityAtZeroOneInfinity v 4 ((r 0 - r 1) * (r 2 - r 3) / ((r 0 - r 2) * (r 1 - r 3)))

def CubeRatioLocalOrder : Prop := ∀ (F : Type) [Field F] (v : Valuation F (WithZero (Multiplicative ℤ))) (ζ X Y Z : F),
  ζ ^ 2 + ζ + 1 = 0 → v 3 = 1 → v (X ^ 3 - Y ^ 3) = 1 → v (Y ^ 3 - Z ^ 3) = 1 → v (Z ^ 3 - X ^ 3) = 1 →
    HasMinMultiplicityAtZeroOneInfinity v 9 (-((X - ζ * Y) * (ζ * Y - ζ ^ 2 * Z) * (ζ ^ 2 * Z - X)) / ((X - Y) * (Y - Z) * (Z - X)))

def SquareBoundFromRadicalEstimates : Prop := AbsoluteHeightProperties → SimultaneousRadicalExtensionBound → PowerConditionsUnderExtension → RadicalBoundFromLocalOrders → SquareCrossRatioLocalOrder → FivePointSquareHeightBound
def CubeBoundFromRadicalEstimates : Prop := AbsoluteHeightProperties → SimultaneousRadicalExtensionBound → PowerConditionsUnderExtension → RadicalBoundFromLocalOrders → CubeRatioLocalOrder → FourPointCubeHeightBound
def PowerBoundFromRadicalEstimate : Prop := AbsoluteHeightProperties → RadicalBoundFromLocalOrders → ThreePointPowerHeightBound

def SimpleRootDiscriminantBound : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (f : F[X])
  (ρ : L), aeval ρ f = 0 → aeval ρ (derivative f) ≠ 0 → IntermediateField.adjoin F {ρ} = ⊤ →
    normalizedLogDiscriminant2 L ≤ normalizedLogDiscriminant2 F + f.natDegree * (coefficientHeightSum4 f + 2)
def RootDiscriminantFromDifferent : Prop := AbsoluteHeightProperties → DifferentDerivativeValuation → LogDiscriminantBoundFromDifferent → SimpleRootDiscriminantBound

def SquarefreeSplittingFieldBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), Squarefree f →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (α : Fin f.natDegree → L),
    finrank ℚ L ≤ f.natDegree.factorial * finrank ℚ F ∧ Function.Injective α ∧
    f.map (algebraMap F L) = C (algebraMap F L f.leadingCoeff) * ∏ i, (X - C (α i)) ∧
    (∀ i, ht (α i) ≤ coefficientHeightSum4 f + 1) ∧ normalizedLogDiscriminant2 L ≤ normalizedLogDiscriminant2 F + f.natDegree ^ 2 * (coefficientHeightSum4 f + 2)
def SplittingBoundFromSimpleRoot : Prop := AbsoluteHeightProperties → SimpleRootDiscriminantBound → SquarefreeSplittingFieldBounds

def BadPlaceSumHeightBound : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (b : ι → F), (∀ i, b i ≠ 0) →
  0 ≤ normalizedBadPrimeLogSum b ∧ normalizedBadPrimeLogSum b ≤ 2 * ∑ i, ht (b i)

def SuperellipticBoundFromPowerCases : Prop := AbsoluteHeightProperties → SquarefreeSplittingFieldBounds → BadPlaceSumHeightBound → FivePointSquareHeightBound → FourPointCubeHeightBound → ThreePointPowerHeightBound → SuperellipticBoundFromSharpInequality
def PairedImplicationsFromCommonHypothesis : Prop := SuperellipticBoundFromSharpInequality → (UniformNumberFieldAbc → GridBoundary) ∧ (ComputableNumberFieldAbc → ComputableSuperellipticHeightBound)

end ArithmeticCore.WittRelations2
