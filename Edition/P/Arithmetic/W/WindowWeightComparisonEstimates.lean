/- Reading edition
Defines interpolation, degree, and centered norm estimates for generic fibers, together
with interlacing mass bounds and a quantitative Witt representation statement for
coordinate transvections.
-/

import P.Arithmetic.W.WindowWeightInterpolationData

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.WindowWeightTheory
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible

def DatumOfGeodesicProfile : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntegerObservable) (z : σ → ℝ) (α γ : σ)
      (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    JointLawApproximation Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.isFiniteBasic y →
        LocalModels.IsIntegerStep y ρ →
    Nonempty (Datum3 Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def AdaptedOfWithinBounds : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') (s : ℤ × ℤ), F.withinBounds s → F.E.IsAdapted (intPairToRat s)

def LeftEstimate : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (s : ℤ × ℤ),
    A.isFiniteBasic y → F.withinBounds s → A.isFiniteBasic (F.eval2 s) ∧ LocalModels.IsIntegerStep (F.eval2 s) (k * ρ) ∧
        (F.eval2 s).mean2 =
        k * y.mean2 ∧
      d.D (F.eval2 s) ≤ F.UpperStack S + (k * ρ : ℝ) ^ 2 * ht s

def CenteredFiberNormInvariant : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.withinBounds s → F.withinBounds s' →
        norm2 (F.eval2 s).center2 = norm2 (F.eval2 s').center2

def ThreeTermComparison : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.isFiniteBasic y → IsWittRepresentation S Z a y e p m →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧
        2 * H < S.pmin → F.withinBounds s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := mass2 n S.κ (fun j => a (α, j)) - mass2 n S.κ (fun j => a (γ, j)) + S.rhoRight2 k
        (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.UpperStack S / S.η + 2 * (k + 1) * T
    IsWittRepresentation S (transvectionElem Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.eval2 s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', StructuralData S Z (p - π') m'' → m' + m'' < S.W.card →
        k * weightDist S a 0 ^ 2 - μ - δ * weightDist S a 0 ≤ norm2 (F.eval2 s).center2 * weightDist S a 0 ∧ norm2 (F.eval2 s).center2 ≤
            k * weightDist S a 0 + δ

def PrimePowerCombinationApproximation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → SampleDomain → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    PrimePowerCombinationLaws ζ κ κ₁ l → CoordinateUpdateGramBound ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → Uniform2 (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω)
        a) ≤ e₀) →
    dist x (perfectFieldFiltration (K := AlgebraicClosure (ZMod p)) p (fun v => residueProjectivePoint (N v : ZMod p)) u
        (residueProjectivePoint ((s₁ : ZMod p) / s₂))) ≤ b →
    let updatedE := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := norm2 (ζ E a)
    let δ := k * e₀ + b
    let μ := mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ pairing2 x (ζ updatedE a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ updatedE a) ≤ δ / k + √(2 * μ / k) ∧
      norm2 x ≤ k * r + δ

def DegreeEstimate : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (s : ℤ × ℤ) (T : ℝ),
    F.withinBounds s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.ForMostGoodPrimes (4 * (k * ρ) * F.UpperStack S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.restrictValue P (F.eval2 s)) (perfectFieldFiltration (K := AlgebraicClosure (ZMod P)) P (fun v =>
          residueProjectivePoint (N v : ZMod P))
        (fun v => A.restrictValue P (F.E.z v)) (residueProjectivePoint ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def FiltrationInterpolation : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n),
    A.isFiniteBasic y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.UpperStack S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).nu2 (m • (k : ℝ≥0)⁻¹ • F.eval2 (0, 1)))
            ((A.pl ℓ).nu2 (m • (k : ℝ≥0)⁻¹ • F.eval2 ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (norm2 (F.eval2 (0, 1)).center2 / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def InterlacingMassDifferenceBounds : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → InterlacingTails a a' →
    0 ≤ mass2 n κ a - mass2 n κ a' ∧ mass2 n κ a - mass2 n κ a' ≤ n * κ

def TransvectionWittRepresentationBound : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerObservable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum3 Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ} (S : FrobeniusData d n)
    (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    ParameterSet S b J t → ContainsSpecialLinear2 n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.isFiniteBasic y →
            IsWittRepresentation S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.withinBounds s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.UpperStack S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.eval2 s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      IsWittRepresentation S (transvectionElem Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.eval2 s) (e + 1 + S.lam * √(n / k)) (p - π')
          (m + J ^ 5)

def CoreTransvectionFiberLaws : Prop := PrimePowerCombinationApproximation ∧ DegreeEstimate ∧ DatumOfGeodesicProfile ∧
    AdaptedOfWithinBounds ∧ LeftEstimate ∧ CenteredFiberNormInvariant ∧ ThreeTermComparison ∧
    FiltrationInterpolation ∧ InterlacingMassDifferenceBounds

def TransvectionTransferStatement : Prop := TransvectionWittRepresentationBound

end ArithmeticCore.E.WindowWeightTheory
