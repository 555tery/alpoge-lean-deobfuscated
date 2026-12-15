/- Reading edition
Defines quantitative hyperplane covering statements and auxiliary bounds for specialized
polynomial roots, heights, iterated logarithmic derivatives, generalized Wronskians and
polynomial linear systems.
-/

module
public import P.Consequences.U.UnitEquationGaussianZeroSumReductions
public import P.Vojta.A.ArithmeticHeightConjectureForms
public import P.Vojta.A.AlgebraicSizeEstimateAssembly
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults

namespace PolynomialLinearSystemHeight

open NumberField Height IsDedekindDomain Real Module MvPolynomial StatementData Heights7 ArithmeticCore.V.Vojta

def coefficientTableCount (E m : ℕ) : ℕ := (2 ^ (E + 1) + 1) ^ ((m + 1) ^ E)

def specializedRootCountBound (E m : ℕ) : ℕ := E * coefficientTableCount E m ^ (E + 1)

def boundedSpecializationRoots {F σ : Type} [Field F] (E : ℕ) (y : σ → F) : Set F :=
  {c | ∃ q : Polynomial (MvPolynomial σ ℤ), UnivariateCoefficientBound E q ∧
    q.map (aeval y).toRingHom ≠ 0 ∧ (q.map (aeval y).toRingHom).eval c = 0}

def previousPointCoordinates {F : Type} {k n : ℕ} (p : Fin k → Fin n → F) (j : Fin k) :
    {l : Fin k × Fin n // l.1 < j} → F :=
  fun l => p l.1.1 l.1.2

def exponentialHeightBound (n d : ℕ) (H : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * (2 ^ (d + 2) * exp (d * H)) ^ (d + 1)) ^ n

def multiIndexDerivative {K : Type} [CommRing K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (α : Fin r → ℕ)
    (y : K) : K :=
  (List.finRange r).foldr (fun a z => (⇑(d a))^[α a] z) y

def iteratedLogDerivative {K : Type} [Field K] {r : ℕ} (d : Fin r → Derivation ℤ K K) (y : K) :
    List (Fin r) → K
  | [] => y
  | s :: w => d s (iteratedLogDerivative d y w) / iteratedLogDerivative d y w

def logDerivativePolynomialBound (a : ℕ) : ℕ := a * a + a

def linearSystemHeightFactor (n b : ℕ) : ℕ := (n + 1).factorial * 2 ^ (n * b + n + 1)

def UniformHeightWindowCover (G : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n κ : ℕ) (V : ℝ)
    (CellAssignment : Finset (HeightOneSpectrum (𝓞 F))), 1 ≤ n → 1 ≤ V → normalizedLogNormSum2 CellAssignment ≤ κ * V →
      CoveredByHyperplanes (heightWindowSolutions (n := n) CellAssignment V κ)
        (G (n + κ + finrank ℚ F + (discr F).natAbs))

def HeightWindowCoverOfUniformCover : Prop := ∀ G : ℕ → ℕ, UniformHeightWindowCover G → HeightWindowHyperplaneCover

def UniformCoverOfIteratedLift : Prop :=
  ∀ G G' : ℕ → ℕ, IteratedLift 4 G G' → TangentMinorHeightBound G (growthValue G) → Size2.BoxEstimates G → Field.charZeroPolynomialStatement →
    Field.JacobianStatement → Field.CharZeroFieldReduction → UniformHeightWindowCover G'

def SpecializedRootCountEstimate : Prop :=
  ∀ (F σ : Type) [Field F] [Fintype σ] (E : ℕ) (y : σ → F),
    (boundedSpecializationRoots E y).Finite ∧ (boundedSpecializationRoots E y).ncard ≤ specializedRootCountBound E (Fintype.card σ)

def SequentialHyperplaneAvoidance : Prop :=
  ∀ (F : Type) [Field F] (n k E : ℕ) (T : Set (Fin n → F)), 1 ≤ n →
    ¬ CoveredByHyperplanes T (specializedRootCountBound E (k * n) ^ n) →
    ∃ p : Fin k → Fin n → F, (∀ j, p j ∈ T) ∧ ∀ (j : Fin k) (c : Fin n → F), c ≠ 0 →
      (∀ i, c i ∈ boundedSpecializationRoots E (previousPointCoordinates p j)) → ∑ i, c i * p j i ≠ 0

def AvoidanceOfRootCountEstimate : Prop := SpecializedRootCountEstimate → SequentialHyperplaneAvoidance

def BoundedHeightTupleCount : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (H : ℝ),
    {t : Fin n → F | normalizedLogHeight2 t ≤ H}.Finite ∧
      (({t : Fin n → F | normalizedLogHeight2 t ≤ H}.ncard : ℕ) : ℝ) ≤ exponentialHeightBound n (finrank ℚ F) H

def GeneralizedWronskianCriterion2 : Prop :=
  ∀ (K : Type) [Field K] (r n : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) →
    ∀ u : Fin n → K, (∀ c : Fin n → K, (∀ i a, d a (c i) = 0) → ∑ i, c i * u i = 0 → c = 0) →
      ∃ α : Fin n → Fin r → ℕ, (∀ l, ∑ a, α l a ≤ (l : ℕ)) ∧
        (Matrix.of fun l i => multiIndexDerivative d (α l) (u i)).det ≠ 0

def LogDerivativePolynomialExpansion : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (d : Fin r → Derivation ℤ K K),
    (∀ a b y, d a (d b y) = d b (d a y)) → ∀ (α : Fin r → ℕ) (y : K),
      ∃ P : MvPolynomial (List (Fin r)) ℤ, Bounded2 (logDerivativePolynomialBound (∑ a, α a)) P ∧
        (∀ w ∈ P.vars, 1 ≤ w.length ∧ w.length ≤ ∑ a, α a) ∧
          multiIndexDerivative d α y = y * aeval (iteratedLogDerivative d y) P

def SUnitExceptionalHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (y : Fin N → F)
    (CellAssignment : Finset (HeightOneSpectrum (𝓞 F))) (L : Finset (Fin N)), (∀ l, y l ≠ 0) →
    (∀ l ∉ L, IsSUnit CellAssignment (y l)) →
      conductorHeight y ≤ normalizedLogNormSum2 CellAssignment + 2 * ∑ l ∈ L, logHeight₁ (y l) / finrank ℚ F

def PolynomialLinearSystemHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n b : ℕ) (κ : Type) [Fintype κ]
    (P : Fin n → Fin n → MvPolynomial κ ℤ), (∀ l i, Bounded2 b (P l i)) →
    ∀ (z : κ → F) (t : Fin n → F), (Matrix.of fun l i => aeval z (P l i)).det ≠ 0 →
      (∀ l, ∑ i, aeval z (P l i) * t i = if (l : ℕ) = 0 then 1 else 0) →
        normalizedLogHeight2 t ≤ linearSystemHeightFactor n b * (∑ c, logHeight₁ (z c) / finrank ℚ F + 1)

end PolynomialLinearSystemHeight

end ArithmeticResults
