/- Reading edition
Defines the reductions from exceptional Galois images to compatible torsion data and the
analytic, arithmetic, and interpolation estimates used to bound exceptional primes.
-/

module
public import P.Consequences.E.EllipticTorsionBoundHypotheses

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open StatementData Real Module Matrix Complex
open scoped Classical

def RestrictedTorsionImageExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W), 5 ≤ p → IsTorsionBasis W p e → ¬ GaloisImageContainsSL W p →
      ∃ (K : IntermediateField F (AlgebraicClosure F)) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))),
        FiniteDimensional F K ∧ finrank F K ≤ 60 ∧ IsExceptionalMatrixSpace A ∧
        ∀ σ ∈ K.fixingSubgroup, ∃ g ∈ A, IsUnit g ∧ ∀ a, galoisAction W σ (e a) = e (a ᵥ* g)

def GaloisImageReduction : Prop := GLTwoSubgroupDichotomy → PrimeToPSubgroupClassification → RestrictedTorsionImageExists

def ExceptionalTorsionDataExists : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime], W.Δ ≠ 0 →
    NoComplexMultiplication W → 5 ≤ p → ¬ GaloisImageContainsSL W p →
      ∃ (L : IntermediateField ℚ AlgebraicNumbers2) (_ : NumberField L) (j : L) (Λ : PeriodPair)
        (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), finrank ℚ L ≤ 4320 * finrank ℚ F ∧
        ht j = ht (jInv2 W) ∧ IsReducedPeriodPair Λ ∧ HasOnlyIntegralLatticeMultipliers Λ ∧ IsExceptionalMatrixSpace A ∧
        IsCompatibleTorsionData L j Λ A

def TorsionDataFromUniformization : Prop :=
  CompatiblePeriodPairExists → ComplexUniformization3 → GeometricTorsionProductIdentity → RestrictedTorsionImageExists →
      ExceptionalTorsionDataExists

def NormalizerExclusion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), p.Prime → 5 ≤ p →
    HasCartanNormalizerImage W p → ¬ GaloisImageContainsSL W p

def ExceptionalPrimeBound : Prop := ExceptionalTorsionDataExists → CompatibleTorsionPrimeBound → NormalizerExclusion →
    ExplicitPrimeBoundConjunction

def NonarchimedeanTorsionXBound2 : Prop :=
  ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (m : ℕ) (x y : K) (h),
    IsNonarchimedean v → v W.a₁ ≤ 1 → v W.a₂ ≤ 1 → v W.a₃ ≤ 1 → v W.a₄ ≤ 1 → v W.a₆ ≤ 1 →
    m • (.some x y h : W.toAffine.Point) = 0 → v ((m : K) ^ 2 * x) ≤ 1

def WeierstrassPBounds : Prop :=
  ∀ Λ : PeriodPair, IsReducedPeriodPair Λ →
    (∀ (z : ℂ) (δ : ℝ), 0 < δ → (∀ ω ∈ Λ.lattice, δ ≤ ‖z - ω‖) →
      ‖Λ.weierstrassP z‖ ≤ δ⁻¹ ^ 2 + 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2) ∧
    ∀ R : ℝ, 1 ≤ R → ∑' v : Fin 2 → ℤ, (if R ≤ ‖v‖ then ‖v 0 * Λ.ω₁ + v 1 * Λ.ω₂‖⁻¹ ^ 4 else 0) ≤
      30 / (R ^ 2 * ‖Λ.ω₁‖ ^ 4)

def HalfPeriodSecondDerivativeBounds : Prop :=
  ∀ Λ : PeriodPair, 6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2 ≠ 0 ∧ (1 ≤ |(Λ.ω₂ / Λ.ω₁).im| →
    ‖6 * Λ.weierstrassP (Λ.ω₂ / 2) ^ 2 - Λ.g₂ / 2‖ ≤
      10 ^ 4 / ‖Λ.ω₁‖ ^ 4 * Real.exp (-π * |(Λ.ω₂ / Λ.ω₁).im|))

def ComplexTorsionXBound : Prop :=
  ∀ (c₄ c₆ x y : ℂ) (m : ℕ) (h), c₄ ^ 3 - c₆ ^ 2 = 1728 → 1 ≤ m →
    m • (.some x y h : (⟨0, 0, 0, -27 * c₄, -54 * c₆⟩ : WeierstrassCurve ℂ).toAffine.Point) = 0 →
      ‖x‖ ≤ 10 ^ 9 * m ^ 2 * max 1 ‖c₄‖

def ComplexTorsionBoundFromPeriods : Prop :=
  CompatiblePeriodPairExists → ComplexUniformization3 → LatticePeriodLowerBound → WeierstrassPBounds →
      HalfPeriodSecondDerivativeBounds → ComplexTorsionXBound

def PeriodAndPolynomialValueBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (l : ℝ), 3 ≤ p → IsReducedPeriodPair Λ →
    IsCompatibleTorsionData L j Λ A → l = torsionHeightBound (finrank ℚ L) (ht j) p →
      ‖Λ.ω₂ / Λ.ω₁‖ ≤ l ∧ ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) ∧
      ∀ (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L), (∀ i, val i = Λ.g₂ / 2 ∨
        ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p), val i = Λ.weierstrassP (halfPeriodAddTorsionLift Λ h a) ∨
          val i = Λ.derivWeierstrassP (halfPeriodAddTorsionLift Λ h a)) →
        ((γ : AlgebraicNumbers2) : ℂ) = MvPolynomial.aeval val P → γ ≠ 0 →
          -(finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) + l / 10 * P.totalDegree) ≤
            Real.log ‖((γ : AlgebraicNumbers2) : ℂ)‖

def ValueBoundsFromTorsionEstimates : Prop :=
  ComplexUniformization3 → LatticePeriodLowerBound → HalfPeriodSecondDerivativeBounds → NonarchimedeanTorsionXBound2 →
      ComplexTorsionXBound →
    PeriodAndPolynomialValueBounds

def InvariantLineHeightLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (ν : Fin 2 → ℤ), IsReducedPeriodPair Λ → (fun i => (ν i : ZMod p)) ≠ 0 →
    IsCompatibleTorsionData L j Λ (rowLineStabilizer fun i => (ν i : ZMod p)) →
    torsionHeightBound (finrank ℚ L) (ht j) p ^ 30 < p → p < max (ν 0).natAbs (ν 1).natAbs ^ 4

def LineHeightFromValueBounds : Prop := HalfPeriodSecondDerivativeBounds → PeriodAndPolynomialValueBounds → InvariantLineHeightLowerBound

def OrthonormalColumnBasis : Prop :=
  ∀ (n : Type) [Fintype n] (M : Matrix n n ℂ), ‖M.trace‖ ^ 2 ≤ M.rank * ∑ i, ∑ k, ‖M i k‖ ^ 2

noncomputable def torsionSecondDerivativeSum {p : ℕ} (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)) : ℂ :=
  ∑ a ∈ s, (6 * Λ.weierstrassP (torsionLift Λ a) ^ 2 - Λ.g₂ / 2)

def IndependentTorsionSumsExist : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))), 10 ^ 8 ≤ p →
    IsReducedPeriodPair Λ → IsExceptionalMatrixSpace A → (∀ ν : Fin 2 → ℤ, (fun i => (ν i : ZMod p)) ≠ 0 →
      A = rowLineStabilizer (fun i => (ν i : ZMod p)) → p < max (ν 0).natAbs (ν 1).natAbs ^ 4) →
      ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
        p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
        (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
        LinearIndependent ℂ fun i m => torsionSecondDerivativeSum Λ (S i m)

def IndependentSumsFromRankBound : Prop := OrthonormalColumnBasis → WeierstrassPBounds → IndependentTorsionSumsExist

def WeierstrassDerivativePolynomials : Prop :=
  ∀ k : ℕ, ∃ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ k + 1 ∧
    ∑ m ∈ P.support, (P.coeff m).natAbs ≤ 7 ^ k * k.factorial ∧ ∀ (Λ : PeriodPair), ∀ z ∉ Λ.lattice,
      iteratedDeriv k Λ.weierstrassP z =
        MvPolynomial.aeval ![Λ.weierstrassP z, Λ.derivWeierstrassP z, Λ.g₂ / 2] P

def AuxiliaryDerivativeLowerBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ AlgebraicNumbers2) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (N T : ℕ)
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ) (a k : ℕ),
    3 ≤ p → IsReducedPeriodPair Λ → IsCompatibleTorsionData L j Λ A → N ≤ p ^ 4 → T ≤ p ^ 2 →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) → (∀ i, |b i| ≤ 2 ^ T) → a ≤ T →
    k < T → torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • fun m => torsionSecondDerivativeSum Λ (S i m)) ![1, (a : ℕ)] k = 0 ∨
      Real.exp (-(torsionHeightBound (finrank ℚ L) (ht j) p ^ 2 * T / 10)) ≤
        ‖torsionDirectionalDeriv Λ (∑ i, (b i : ℂ) • fun m => torsionSecondDerivativeSum Λ (S i m)) ![1, (a : ℕ)] k‖

def DerivativeBoundFromPolynomialValues : Prop := WeierstrassDerivativePolynomials → PeriodAndPolynomialValueBounds →
    AuxiliaryDerivativeLowerBound

def AuxiliaryFunctionConstruction : Prop :=
  WeierstrassPBounds → LatticePeriodLowerBound → PeriodAndPolynomialValueBounds → InvariantLineHeightLowerBound →
      IndependentTorsionSumsExist → AuxiliaryDerivativeLowerBound →
    AuxiliaryCombinationExists → VanishingOrderSubgroupBound → CompatibleTorsionPrimeBound

def StripInterpolation : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 ≤ Y → AnalyticOnNhd ℂ φ {t | |t.im| ≤ Y} →
    (∀ t, |t.im| ≤ Y → φ (t + 1) = φ t ∧ ‖φ t‖ ≤ M) → (∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) →
    ∀ t : ℂ, |t.im| ≤ 1 / n → ‖φ t‖ ≤ 60 * n * ε + 30 * M * Real.exp (-π * n * Y)

def DiskInterpolationBound : Prop :=
  ∀ (φ : ℂ → ℂ) (r M ε : ℝ) (n : ℕ), 1 ≤ n → 0 < r → r ≤ 1 / 2 →
    AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) → (∀ s, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ i < n, ‖φ (r * cexp (2 * π * I * (i : ℕ) / n))‖ ≤ ε) →
    ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def PeriodicPoleClearingBounds : Prop :=
  ∀ (p : ℕ) (Λ : PeriodPair) (l Y : ℝ) (ω : ℂ), Odd p → IsReducedPeriodPair Λ → 10 ≤ l → l ≤ Y →
    ‖Λ.ω₂ / Λ.ω₁‖ ≤ l → ω = Λ.ω₁ ∨ ω = Λ.ω₂ → ∃ (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ),
      (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
        AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
          ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
          (ω / 2 + t * ω / p + torsionLift Λ a ∉ Λ.lattice →
            G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + torsionLift Λ a))

def SineProductBounds : Prop := WeierstrassPBounds → PeriodicPoleClearingBounds

def PigeonholeSmallCombination : Prop :=
  ∀ (N H : ℕ) (ι : Type) [Fintype ι] (u : ι → Fin N → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
    (∀ i, H * ∑ k, ‖u i k‖ ≤ M) → (5 * M / ε) ^ (2 * Fintype.card ι) < (H + 1 : ℝ) ^ N →
      ∃ b : Fin N → ℤ, b ≠ 0 ∧ (∀ k, |b k| ≤ H) ∧ ∀ i, ‖∑ k, (b k : ℂ) * u i k‖ ≤ ε

def TranscendenceParameterChoice : Prop := StripInterpolation → DiskInterpolationBound → PeriodicPoleClearingBounds →
    PigeonholeSmallCombination → AuxiliaryCombinationExists

end ArithmeticResults.EllipticTorsionTheory
