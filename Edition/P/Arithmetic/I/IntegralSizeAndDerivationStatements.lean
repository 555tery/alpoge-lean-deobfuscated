/- Reading edition
Defines size bounds for integral elements and field quotients, coordinate derivations and
Jacobians, and formulates specialization, lifting and algebraic representation estimates.
-/

module
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField

abbrev IntegerPolynomialRing (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev RationalFunctionField4 (s : ℕ) := FractionRing (IntegerPolynomialRing s)
abbrev FunctionFieldAlgebraicClosure (s : ℕ) := AlgebraicClosure (RationalFunctionField4 s)
abbrev IntegralFunctionRing (s : ℕ) := integralClosure (IntegerPolynomialRing s) (FunctionFieldAlgebraicClosure s)
abbrev IntermediateFunctionField (s : ℕ) := IntermediateField (RationalFunctionField4 s) (FunctionFieldAlgebraicClosure s)

abbrev integralClosureInclusion {s : ℕ} : IntegerPolynomialRing s →+* IntegralFunctionRing s := algebraMap (IntegerPolynomialRing s) (IntegralFunctionRing s)

def coordinateVariable2 {s : ℕ} (K : IntermediateFunctionField s) (i : Fin s) : K :=
  algebraMap (RationalFunctionField4 s) K (algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) (MvPolynomial.X i))

def HasComplexGrowthBound (X b : ℕ) {s : ℕ} (y : IntegralFunctionRing s) : Prop :=
  ∀ (χ : IntegralFunctionRing s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (integralClosureInclusion (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

def HasBoundedFractionRepresentation (X b : ℕ) {s : ℕ} {K : IntermediateFunctionField s} (f : K) : Prop :=
  ∃ y z : IntegralFunctionRing s, (y : FunctionFieldAlgebraicClosure s) ∈ K ∧ (z : FunctionFieldAlgebraicClosure s) ∈ K ∧ HasComplexGrowthBound X b y ∧ HasComplexGrowthBound X b z ∧ z ≠ 0 ∧
    (f : FunctionFieldAlgebraicClosure s) * z = y

structure CoordinateDerivations {s : ℕ} (K : IntermediateFunctionField s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (coordinateVariable2 K j) = if i = j then 1 else 0

def CoordinateDerivations.det {s : ℕ} {K : IntermediateFunctionField s} (𝒟 : CoordinateDerivations K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

def SmallPolynomialProperties : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (Small2 X a P → a ≤ b → Small2 X b P) ∧ (Small2 X b P → Small2 X b (-P)) ∧
    (Small2 X a P → Small2 X b P' → Small2 X (max a b + 1) (P + P')) ∧
    (Small2 X a P → Small2 X b P' → Small2 X (a + b) (P * P')) ∧
    (∀ i, Small2 X b P → Small2 X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), Small2 X a P → (∀ i, Small2 X b (Q i)) → Small2 X (a + a * b) (aeval Q P)

def ComplexGrowthBoundProperties : Prop :=
  ∀ (s X a b : ℕ) (y y' : IntegralFunctionRing s), 2 ≤ X →
    (HasComplexGrowthBound X a y → a ≤ b → HasComplexGrowthBound X b y) ∧ (HasComplexGrowthBound X b y → HasComplexGrowthBound X b (-y)) ∧
    (HasComplexGrowthBound X a y → HasComplexGrowthBound X b y' → HasComplexGrowthBound X (max a b + 1) (y + y')) ∧
    (HasComplexGrowthBound X a y → HasComplexGrowthBound X b y' → HasComplexGrowthBound X (a + b) (y * y')) ∧
    (∀ P : IntegerPolynomialRing s, Small2 X b P → HasComplexGrowthBound X b (integralClosureInclusion P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → IntegralFunctionRing s), Small2 X a P → (∀ i, HasComplexGrowthBound X b (v i)) →
      HasComplexGrowthBound X (a + a * b) (aeval v P)) ∧
    ∀ (φ : FunctionFieldAlgebraicClosure s ≃ₐ[RationalFunctionField4 s] FunctionFieldAlgebraicClosure s) (hφ : IsIntegral (IntegerPolynomialRing s) (φ y)), HasComplexGrowthBound X b y →
      HasComplexGrowthBound X b (⟨φ y, hφ⟩ : IntegralFunctionRing s)

def ComplexSpecializationExists : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : IntegralFunctionRing s →+* ℂ, ∀ i, χ (integralClosureInclusion (MvPolynomial.X i)) = t i

def MonicRootGrowthBound : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (IntegralFunctionRing s)) (y : IntegralFunctionRing s), 2 ≤ X → q.Monic → (∀ k, HasComplexGrowthBound X b (q.coeff k)) →
    q.IsRoot y → HasComplexGrowthBound X (b + 1) y

def MonicFactorizationLifting : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (IntegralFunctionRing s)) (χ : IntegralFunctionRing s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → IntegralFunctionRing s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def PolynomialRootLifting : Prop :=
  ∀ (s : ℕ) (q : Polynomial (IntegralFunctionRing s)) (χ : IntegralFunctionRing s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def PolynomialBoundsOfComplexGrowth : Prop :=
  ∀ (X b s : ℕ) (P : IntegerPolynomialRing s), 2 ≤ X → HasComplexGrowthBound X b (integralClosureInclusion P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ Small2 X (b + s * b) P

def PolynomialBoundsOfComplexSpecialization : Prop := ComplexSpecializationExists → PolynomialBoundsOfComplexGrowth

def MinpolyAndComplementaryFactorBounds : Prop :=
  ∀ (X b N s : ℕ) (K : IntermediateFunctionField s) [FiniteDimensional (RationalFunctionField4 s) K] (y : IntegralFunctionRing s) (hy : (y : FunctionFieldAlgebraicClosure s) ∈ K),
    2 ≤ X → Module.finrank (RationalFunctionField4 s) K ≤ N → HasComplexGrowthBound X b y →
    SmallUnivariate X ((s + 1) * (N * b + N)) (minpoly (IntegerPolynomialRing s) y) ∧ (minpoly (IntegerPolynomialRing s) y).natDegree ≤ N ∧
    (∃ P : IntegerPolynomialRing s, algebraMap (IntegerPolynomialRing s) (RationalFunctionField4 s) P = Algebra.trace (RationalFunctionField4 s) K ⟨y, hy⟩ ∧ HasComplexGrowthBound X (b + N) (integralClosureInclusion P)) ∧
    ∃ (P : IntegerPolynomialRing s) (y' : IntegralFunctionRing s), (y' : FunctionFieldAlgebraicClosure s) ∈ K ∧ integralClosureInclusion P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      HasComplexGrowthBound X (2 * (N * b + N)) (integralClosureInclusion P) ∧ HasComplexGrowthBound X (2 * (N * b + N)) y'

def BoundedCommonDenominatorRepresentation (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntegralFunctionRing s), 2 ≤ X → s ≤ b → HasComplexGrowthBound X b Θ → (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b →
    ∃ ν : IntegerPolynomialRing s, ν ≠ 0 ∧ Small2 X (G b) ν ∧
      (∃ e : Polynomial (IntegerPolynomialRing s),
        Polynomial.aeval Θ (minpoly (IntegerPolynomialRing s) Θ).derivative * Polynomial.aeval Θ e = integralClosureInclusion (ν ^ 2)) ∧
      ∀ y : IntegralFunctionRing s, (y : FunctionFieldAlgebraicClosure s) ∈ (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯ → HasComplexGrowthBound X b y →
        ∃ e : Polynomial (IntegerPolynomialRing s), SmallUnivariate X (G b) e ∧ integralClosureInclusion ν * y = Polynomial.aeval Θ e

def CoordinateDerivationsExist : Prop :=
  ∀ (s : ℕ) (K : IntermediateFunctionField s) [FiniteDimensional (RationalFunctionField4 s) K], Nonempty (CoordinateDerivations K)

def DerivationChainRule : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def BoundedFractionOperations (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : IntermediateFunctionField s) [FiniteDimensional (RationalFunctionField4 s) K] (𝒟 : CoordinateDerivations K), 2 ≤ X → s ≤ b →
    Module.finrank (RationalFunctionField4 s) K ≤ b →
    (∀ f : K, HasBoundedFractionRepresentation X b f → HasBoundedFractionRepresentation X b f⁻¹ ∧ ∀ i, HasBoundedFractionRepresentation X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, HasBoundedFractionRepresentation X b (v a)) → HasBoundedFractionRepresentation X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, HasBoundedFractionRepresentation X b (v i)) →
      Small2 X b P → HasBoundedFractionRepresentation X (G b) (aeval v P)

def BoundedRelationWithNonzeroPartials (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : IntegralFunctionRing s) (𝒟 : CoordinateDerivations (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯) (v : Option (Fin s) → (RationalFunctionField4 s)⟮(Θ : FunctionFieldAlgebraicClosure s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → HasComplexGrowthBound X b Θ → (minpoly (IntegerPolynomialRing s) Θ).natDegree ≤ b → (∀ o, HasBoundedFractionRepresentation X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, Small2 X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0

def MinpolyBoundsOfGrowthBounds : Prop := ComplexGrowthBoundProperties → PolynomialBoundsOfComplexGrowth → MinpolyAndComplementaryFactorBounds

end ArithmeticCore.UniformSelection.PolyNorms
