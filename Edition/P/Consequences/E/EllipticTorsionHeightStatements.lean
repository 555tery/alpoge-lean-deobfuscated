/- Reading edition
States height bounds for polynomial values, local-to-global heights, nonarchimedean and
archimedean torsion coordinate bounds on short Weierstrass curves, and period ratio
bounds, with assembly implications between them.
-/

module
public import P.Consequences.E.ExceptionalPrimeBoundReductionSteps

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

open StatementData Real Module NumberField
open scoped Classical

def shortWeierstrassModel {K : Type} [Field K] (c₄ c₆ : K) : WeierstrassCurve K := ⟨0, 0, 0, -27 * c₄, -54 * c₆⟩

def ComplexEmbeddingHeightBound : Prop :=
  ∀ (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (x : L),
    Real.log (max 1 ‖((x : AlgebraicNumbers2) : ℂ)‖) ≤ finrank ℚ L * ht x

def PolynomialEvalHeightBound3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (α : ι → K) (P : MvPolynomial ι ℤ),
    Height.logHeight₁ (MvPolynomial.aeval α P) ≤
      finrank ℚ K * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * Height.logHeight (fun i : Option ι => i.elim 1 α)

def LocalToGlobalHeightBound2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (x : ι → K) (c : K) (N : ℕ) (C : ℝ),
    1 ≤ N → 1 ≤ C → (∀ (v : InfinitePlace K) (i : ι), v (x i) ≤ C * N ^ 3 * max 1 (v c) ^ 2) →
    (∀ (v : FinitePlace K) (i : ι), v (x i) ≤ (v (N : K))⁻¹ ^ 3 * max 1 (v c) ^ 2) →
      Height.logHeight (fun i : Option ι => i.elim 1 x) ≤
        finrank ℚ K * (Real.log C + 6 * Real.log N) + 2 * Height.logHeight₁ c

def NonarchTorsionScaledXBound : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (c₄ c₆ x y : K) (m : ℕ) (h),
    IsNonarchimedean v → c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (shortWeierstrassModel c₄ c₆).toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)

def NonarchimedeanTorsionXBound : Prop := NonarchimedeanTorsionXBound2 → NonarchTorsionScaledXBound

def TorsionPointFromLattice : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ) (n : ℕ), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 → z ∉ Λ.lattice →
    (n : ℂ) * z ∈ Λ.lattice → ∃ h, n • (.some (Λ.weierstrassP z) (Λ.derivWeierstrassP z / 2) h :
      (shortWeierstrassModel (Λ.g₂ / 108) (Λ.g₃ / 216)).toAffine.Point) = 0

def TorsionFromUniformization : Prop := ComplexUniformization3 → TorsionPointFromLattice

def TorsionPointsOverNumberField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → IsCompatibleTorsionData L j Λ A →
    ∃ (M : IntermediateField ℚ AlgebraicNumbers2) (_ : NumberField M) (c₄ c₆ : M), L ≤ M ∧
      ((c₄ : AlgebraicNumbers2) : ℂ) = Λ.g₂ / 108 ∧ ((c₆ : AlgebraicNumbers2) : ℂ) = Λ.g₃ / 216 ∧
      ∀ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), halfPeriodAddTorsionLift Λ h a ∉ Λ.lattice →
        ∃ (x y : M) (hP : (shortWeierstrassModel c₄ c₆).toAffine.Nonsingular x y),
          ((x : AlgebraicNumbers2) : ℂ) = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∧
          ((y : AlgebraicNumbers2) : ℂ) = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a) / 2 ∧
          (2 * p) • (.some x y hP : (shortWeierstrassModel c₄ c₆).toAffine.Point) = 0

def TranslatedTorsionDescent : Prop := TorsionPointFromLattice → TorsionPointsOverNumberField

def TorsionCoordinatePlaceBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 3 ≤ p → IsCompatibleTorsionData L j Λ A →
    ∃ (M : IntermediateField ℚ AlgebraicNumbers2) (_ : NumberField M) (c : M) (β : Finset M), L ≤ M ∧
      ((c : AlgebraicNumbers2) : ℂ) = Λ.g₂ / 108 ∧
      (∀ w : ℂ, (w = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
        w = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∨ w = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a)) →
          ∃ b ∈ β, ((b : AlgebraicNumbers2) : ℂ) = w) ∧
      (∀ b ∈ β, ∀ v : InfinitePlace M, v b ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 (v c) ^ 2) ∧
      ∀ b ∈ β, ∀ v : FinitePlace M, v b ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c) ^ 2

def TorsionCoordinateBounds : Prop :=
  TorsionPointsOverNumberField → NonarchTorsionScaledXBound → ComplexTorsionXBound → TorsionCoordinatePlaceBounds

def HalfPeriodSecondDerivProduct : Prop :=
  ∀ Λ : PeriodPair,
    (6 * Λ.weierstrassP (Λ.ω₁ / 2) ^ 2 - Λ.g₂ / 2) * (6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2) *
      (6 * Λ.weierstrassP ((Λ.ω₁ + Λ.ω₂) / 2) ^ 2 - Λ.g₂ / 2) = -(Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2) / 2

def HalfPeriodProductOfComplexUniformization : Prop := ComplexUniformization3 → HalfPeriodSecondDerivProduct

def NormalizedReducedPeriodBounds : Prop :=
  ∀ Λ : PeriodPair, IsReducedPeriodPair Λ → Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12 →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ 100 + 2 * Real.log (1 + ‖Λ.g₂‖) ∧ ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ)

def PeriodRatioBoundAssembly : Prop :=
  LatticePeriodLowerBound → HalfPeriodSecondDerivativeBounds → ComplexTorsionXBound → TorsionPointFromLattice →
      HalfPeriodSecondDerivProduct →
    NormalizedReducedPeriodBounds

def EllipticHeightAssembly : Prop :=
  ComplexEmbeddingHeightBound → PolynomialEvalHeightBound3 → LocalToGlobalHeightBound2 → TorsionCoordinatePlaceBounds →
      NormalizedReducedPeriodBounds →
    PeriodAndPolynomialValueBounds

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
