/- Reading edition
Defines primitive divisors along projective orbits and formulates reductions from gap
estimates using height growth, separable preimage factors, and bounds on contributions
from earlier iterates.
-/

module
public import P.Consequences.G.GapPrincipleAndRadicalHeightStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module MvPolynomial StatementData

def projectiveDet {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure ProjectiveDynamics (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  onlyTrivialZero : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def applyOverClosure (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def iterateApply (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def isPreperiodic2 (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ projectiveDet (f.iterateApply α i) (f.iterateApply α j) = 0

def hasDistinctSecondPreimage (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.applyOverClosure^[2] γ) 0 = algebraMap F _ β * (f.applyOverClosure^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def iterateForms (φ : ProjectiveDynamics F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (iterateForms φ i) (φ.form e)

def preimageForm (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.iterateForms i 0 - MvPolynomial.C β * f.iterateForms i 1

def isSimplePreimage (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.preimageForm β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.preimageForm β i)) ≠ 0

def hasInfiniteSimpleBackwardOrbit (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.isSimplePreimage β i P.rep}.Infinite

variable [NumberField F]

def IsValuationCloseTo (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def isSimpleTargetHit (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  IsValuationCloseTo v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def isPrimitiveDivisor (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  IsValuationCloseTo v β (f.iterateApply α n) ∧
    ∀ m < n, (f.iterateApply α m) 0 ≠ β * (f.iterateApply α m) 1 → ¬ IsValuationCloseTo v β (f.iterateApply α m)

end ProjectiveDynamics

def EventualPrimitiveDivisors (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.isPreperiodic2 α →
    f.hasDistinctSecondPreimage β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.isPrimitiveDivisor α β n v

def EventualSimplePrimitiveDivisors (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.isPreperiodic2 α →
    f.hasInfiniteSimpleBackwardOrbit β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.isPrimitiveDivisor α β n v ∧ ProjectiveDynamics.isSimpleTargetHit v β (f.iterateApply α n)

def IntegerOrbitPrimitiveDivisors : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def GapToPrimitiveDivisors : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], FieldGapPrincipleAll F → EventualPrimitiveDivisors F

def GapToSimplePrimitiveDivisors : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], FieldGapPrincipleAll F → EventualSimplePrimitiveDivisors F

def RationalGapToIntegerOrbitDivisors : Prop := FieldGapPrincipleAll ℚ → IntegerOrbitPrimitiveDivisors

namespace ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

def dehomogenize4 (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def affineRatio (x : Fin 2 → F) : F := x 0 / x 1

def IsFreshPreimageFactor (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ dehomogenize4 (f.preimageForm β i) ∧
    (∀ s < i, IsCoprime g (dehomogenize4 (f.preimageForm β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (affineRatio (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def normalizedProjectiveHeight (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def sameProjectiveReduction (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (projectiveDet x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def normalizedLogRadicalAtIntegralPlaces (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def simpleZeroLogCount (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def earlierHitLogCount (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (affineRatio (f.iterateApply α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (affineRatio (f.iterateApply α (n - i)))) < 1 ∧
      ∃ m < n, (f.iterateApply α m) 0 ≠ β * (f.iterateApply α m) 1 ∧ IsValuationCloseTo v β (f.iterateApply α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end ProjectiveDynamics

open ProjectiveDynamics

def IterateFormsEvaluation : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : ProjectiveDynamics F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.iterateForms i e)

def AffineProjectiveHeightEquality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (affineRatio x) = normalizedProjectiveHeight x

def ProjectiveHeightFunctoriality : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |normalizedProjectiveHeight (f.apply x) - d * normalizedProjectiveHeight x| ≤ C

def BoundedProjectiveHeightFinite : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | normalizedProjectiveHeight P.rep ≤ B}.Finite

def IterateHeightUpperBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, normalizedProjectiveHeight (f.apply^[n] y) ≤ (d : ℝ) ^ n * (normalizedProjectiveHeight y + C)

def WanderingOrbitHeightGrowth : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.isPreperiodic2 α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ normalizedProjectiveHeight (f.iterateApply α n) ∧
          normalizedProjectiveHeight (f.iterateApply α n) ≤ C * (d : ℝ) ^ n

def FunctorialityToIterateUpperBound : Prop := ProjectiveHeightFunctoriality → IterateHeightUpperBound

def WanderingHeightGrowthReduction : Prop := ProjectiveHeightFunctoriality → BoundedProjectiveHeightFinite → WanderingOrbitHeightGrowth

def GoodReductionOutsideFiniteSet : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (sameProjectiveReduction v x y → sameProjectiveReduction v (f.apply x) (f.apply y)) ∧ (IsValuationCloseTo v β x ↔
          sameProjectiveReduction v x ![β, 1])

def UnboundedPreimagePolynomialDegree : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F), 2 ≤ d →
    f.hasDistinctSecondPreimage β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.IsFreshPreimageFactor β i g

def LargeSimplePreimageFactors : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (β : F), 2 ≤ d →
    f.hasInfiniteSimpleBackwardOrbit β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.IsFreshPreimageFactor β i g ∧ dehomogenize4 (f.preimageForm β i) = g * h ∧ IsCoprime g h

def SeparableZeroCountLowerBound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ normalizedLogRadicalAtIntegralPlaces g x + C

def SimpleZeroCountLowerBound (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ simpleZeroLogCount g x + C

def GapToSeparableZeroCount : Prop := ∀ (F : Type) [Field F] [NumberField F], FieldGapPrincipleAll F → SeparableZeroCountLowerBound F

def SeparableToSimpleZeroCount : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], SeparableZeroCountLowerBound F → SimpleZeroCountLowerBound F

def EarlierHitLogCountBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : ProjectiveDynamics F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.isPreperiodic2 α → f.IsFreshPreimageFactor β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.earlierHitLogCount α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def PrimitiveDivisorReduction : Prop :=
  IterateFormsEvaluation → AffineProjectiveHeightEquality → WanderingOrbitHeightGrowth → GoodReductionOutsideFiniteSet →
      UnboundedPreimagePolynomialDegree → EarlierHitLogCountBound → GapToSeparableZeroCount →
    GapToPrimitiveDivisors

def SimplePrimitiveDivisorReduction : Prop :=
  IterateFormsEvaluation → AffineProjectiveHeightEquality → WanderingOrbitHeightGrowth → LargeSimplePreimageFactors →
      EarlierHitLogCountBound → GapToSeparableZeroCount →
    SeparableToSimpleZeroCount → GapToSimplePrimitiveDivisors

def ProjectiveToIntegerOrbitDivisors : Prop := EventualPrimitiveDivisors ℚ → IntegerOrbitPrimitiveDivisors

end ArithmeticResults
