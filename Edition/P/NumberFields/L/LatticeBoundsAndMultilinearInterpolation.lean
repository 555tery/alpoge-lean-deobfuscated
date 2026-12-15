/- Reading edition
Defines lattice reduction and approximation estimates, bounded integral bases, and
quantitative interpolation conditions for multilinear polynomials evaluated at algebraic
integers.
-/

import P.NumberFields.U.UniformHeightAndBinaryFormRadicals

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module
open scoped nonZeroDivisors InnerProductSpace

def isTraceFreeDualVector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E) (y : E) : Prop :=
  ∀ x ∈ L, ∃ m : ℤ, ⟪y, x⟫_ℝ = m

def shortLatticeVectorBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), 0 < d → LinearIndependent ℝ b →
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ^ d ≤ √d ^ d * ∏ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖

def isProjectionReduced {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} (b : Fin d → E) : Prop :=
  ∀ i, ∀ x ∈ Submodule.span ℤ (Set.range b), x ∉ Submodule.span ℝ (b '' Set.Iio i) →
    ∀ y ∈ Submodule.span ℝ (b '' Set.Iio i), ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ ‖x - y‖

def projectionReducedBasisExistence : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∃ b' : Fin d → E, LinearIndependent ℝ b' ∧ Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      isProjectionReduced b'

def gramSchmidtDualMinimumBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E) (ρ : ℝ), LinearIndependent ℝ b →
    isProjectionReduced b → (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 →
      isTraceFreeDualVector (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖) →
    ∀ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤ d * ρ

def gramSchmidtRatioBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    isProjectionReduced b → ∀ i j, i ≤ j → ‖InnerProductSpace.gramSchmidt ℝ b i‖ ≤
      Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖InnerProductSpace.gramSchmidt ℝ b j‖

def latticeRoundingBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℕ) (b : Fin d → E), LinearIndependent ℝ b →
    ∀ y ∈ Submodule.span ℝ (Set.range b), ∃ x ∈ Submodule.span ℤ (Set.range b),
      ‖y - x‖ ^ 2 ≤ (∑ i, ‖InnerProductSpace.gramSchmidt ℝ b i‖ ^ 2) / 4

def isLowerUnitriangular {R : Type} [Zero R] [One R] {d : ℕ} (N : Matrix (Fin d) (Fin d) R) : Prop :=
  (∀ i, N i i = 1) ∧ ∀ i j, i < j → N i j = 0

def unitriangularReductionBound : Prop :=
  ∀ (d : ℕ) (N : Matrix (Fin d) (Fin d) ℝ), isLowerUnitriangular N → ∃ U : Matrix (Fin d) (Fin d) ℤ, isLowerUnitriangular U ∧
    ∀ i j, |(U.map (Int.cast : ℤ → ℝ) * N) i j| ≤ (d : ℝ) ^ Nat.clog 2 d ∧
      |(U.map (Int.cast : ℤ → ℝ) * N)⁻¹ i j| ≤ (d : ℝ) ^ Nat.clog 2 d

section Field
variable (F : Type) [Field F] [NumberField F]

def idealApproximationConstant : ℝ := 2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscriminant F)

def integralBasisConstant : ℝ := Real.exp (4 * (1 + Real.log (finrank ℚ F)) ^ 2)

structure IntegralBasisBounds (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) : Prop where
  house_le_of_places : ∀ j, house ((ω j : 𝓞 F) : F) ≤ integralBasisConstant F * Real.exp (logRootDiscriminant F)
  repr_le_house : ∀ (a : 𝓞 F) i, |(ω.repr a i : ℝ)| ≤ integralBasisConstant F * house (a : F)
end Field

def fractionalIdealApproximation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult → ∀ x : mixedEmbedding.mixedSpace F, ∃ u ∈ I,
      ∀ w, mixedEmbedding.normAtPlace w (x - mixedEmbedding F u) ≤ idealApproximationConstant F * N w

def fractionalIdealPlaceBounds : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (I : FractionalIdeal (𝓞 F)⁰ F) (N : InfinitePlace F → ℝ), I ≠ 0 → (∀ w, 0 < N w) →
    ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult →
    ∃ u ∈ I, ∀ w : InfinitePlace F, idealApproximationConstant F * N w ≤ w u ∧ w u ≤ 3 * idealApproximationConstant F * N w

def boundedIntegralRemainder : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (a u : 𝓞 F), u ≠ 0 →
    ∃ c : 𝓞 F, ∀ w : InfinitePlace F, w ((a - c * u : 𝓞 F) : F) ≤ idealApproximationConstant F * w (u : F)

def boundedIntegralBasisExistence : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ ω, IntegralBasisBounds F ω

def squarefreeMonomialDerivative {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (I J : Finset (Fin r)) : R :=
  if I ⊆ J then ∏ i ∈ J \ I, s i else 0

abbrev NonemptySmallSubsets (n r : ℕ) : Type := {I : Finset (Fin r) // 1 ≤ I.card ∧ I.card < n}

structure BoundedInterpolationData (F : Type) [Field F] [NumberField F] (n K : ℕ) (H : ℝ) where
  r : ℕ
  r_le : (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (finrank ℚ F))
  s : Fin r → 𝓞 F
  house_le_of_places : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp H
  off : ∀ i (w : InfinitePlace F), 2 * (K : ℝ) + 4 ≤ w (s i)
  rel : NonemptySmallSubsets n r → Finset (Fin r) → ℤ
  rel_binomial_map_le_norm_defect : ∀ A J, |(rel A J : ℝ)| ≤ Real.exp H
  hRelZero2 : ∀ A, ∑ J, (rel A J : 𝓞 F) * squarefreeMonomialDerivative s ∅ J = 0
  hDetNe34 : (Matrix.of fun I A : NonemptySmallSubsets n r => ∑ J, (rel A J : 𝓞 F) * squarefreeMonomialDerivative s I.1 J).det ≠ 0
  coeffRepresentation : ∀ (Λ : Type) [Fintype Λ] (z : Λ → 𝓞 F), ∃ (m : 𝓞 F) (c : Λ → Finset (Fin r) → ℤ), m ≠ 0 ∧
    house (m : F) ≤ Real.exp ((Fintype.card Λ + 1) * H) ∧
    ∀ l, m * z l = ∑ J, (c l J : 𝓞 F) * squarefreeMonomialDerivative s ∅ J ∧ (z l = 0 → c l = 0) ∧
      ∀ J, |(c l J : ℝ)| ≤ Real.exp ((Fintype.card Λ + 1) * H) * max 1 (house ((z l : 𝓞 F) : F))

def interpolationHeightBound2 (F : Type) [Field F] [NumberField F] (n K : ℕ) : ℝ :=
  400 * n ^ 4 * (1 + Real.log (finrank ℚ F)) ^ 3 * (1 + logRootDiscriminant F + Real.log (K + 1))

def separatedSubsetExistence : Prop := ∀ n r d : ℕ, d * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r →
  ∃ v : Fin d → Finset (Fin r), Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card

def separatedJetLinearIndependence : Prop := ∀ (n r d : ℕ) (v : Fin d → Finset (Fin r)),
  (Pairwise fun a b => 2 * n - 1 ≤ (symmDiff (v a) (v b)).card) →
  LinearIndependent ℂ fun (x : Fin d × {I : Finset (Fin r) // I.card < n}) (J : Finset (Fin r)) =>
    squarefreeMonomialDerivative (fun i => if i ∈ v x.1 then (1 : ℂ) else 0) x.2.1 J

def hasRationalJetInterpolation {F : Type} [Field F] [NumberField F] (n : ℕ) {r : ℕ} (s : Fin r → 𝓞 F) : Prop :=
  ∀ y : {I : Finset (Fin r) // I.card < n} → F, ∃ c : Finset (Fin r) → ℚ,
    ∀ I, ∑ J, (c J : F) * ((squarefreeMonomialDerivative s I.1 J : 𝓞 F) : F) = y I

def boundedInterpolationPointExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F * (r + 1) ^ (2 * n - 2) ≤ 2 ^ r → ∃ s : Fin r → 𝓞 F, hasRationalJetInterpolation n s ∧
      ∀ i j, |ω.repr (s i) j| ≤ (finrank ℚ F * (r + 1) ^ n : ℕ)

def integerShiftPreservesInterpolation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n r : ℕ) (s : Fin r → 𝓞 F) (c : ℤ), hasRationalJetInterpolation n s → hasRationalJetInterpolation n fun i => s i + (c : 𝓞 F)

def boundedInterpolationDataExistence : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n K : ℕ), 0 < n → Nonempty (BoundedInterpolationData F n K (interpolationHeightBound2 F n K))

end ArithmeticCore.NumberFields
