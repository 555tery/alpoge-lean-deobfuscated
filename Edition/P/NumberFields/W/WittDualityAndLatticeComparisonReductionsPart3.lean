/- Reading edition
Defines translated Witt duality and lifting conditions, then formulates reductions from
filtration and distance estimates to comparisons of lattice expressions with normalized
dimension gains.
-/

import P.Arithmetic.E.ExplicitUniformDimensionComparisonPart2
import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.E.UniformDimensionBounds
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure ResidueClosureModel)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def IsCompatibleOver (D : ℕ) (x : CoordIndex dep → ResidueClosureWittVectors p) (y : ι → ResidueClosureWittVectors p) : Prop :=
  ∀ β : CoordIndex dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def IsTranslatedDualityElement (π : ∀ N : ℝ, CoordPolynomial (PrimeFieldClosure p) dep →ₗ[PrimeFieldClosure p] TruncatedDual p dep (PrimeFieldClosure p) N) (e : CoordPolynomial (PrimeFieldClosure p) dep) (y : ι → ResidueClosureWittVectors p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((dualWeightLE p dep (PrimeFieldClosure p) (indicatorWeight2 T) θ).map (LinearMap.mulLeft (PrimeFieldClosure p) e)).map (π N) =
      truncatedAnnihilator p dep (PrimeFieldClosure p) N (translatedWeightAbove dep (PrimeFieldClosure p) y (indicatorWeight2 T) θ)

def HasGradedWittApproximation {A : Type} [Ring A] [Algebra (PrimeFieldClosure p) A] (D : ℕ) (t : WittMultiIndex (WittPolynomials.slotLengths dep) →₀ A)
    (ϱ : CoordPolynomial (PrimeFieldClosure p) dep →ₐ[PrimeFieldClosure p] A) (e : CoordPolynomial (PrimeFieldClosure p) dep) (x : CoordIndex dep → ResidueClosureWittVectors p) : Prop :=
  ∃ J ∈ gradedPiece p (PrimeFieldClosure p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ gradedPiece p (PrimeFieldClosure p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def wittDualityLiftingStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → ResidueClosureWittVectors p) → CoordPolynomial (PrimeFieldClosure p) dep, WittDualityData p dep (PrimeFieldClosure p) π e ∧ (∀ y, IsTranslatedDualityElement π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (PrimeFieldClosure p) A] (D : ℕ) (t : WittMultiIndex (WittPolynomials.slotLengths dep) →₀ A), IsWittRepresentation p (PrimeFieldClosure p) t →
      (∀ I (β : CoordIndex dep), p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) →
      ∃ ϱ ν, Lift p (PrimeFieldClosure p) D t e ϱ ν ∧ ∀ x y, IsCompatibleOver D x y → HasGradedWittApproximation D t ϱ (χ y) x

def asymptoticWittTransportStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteRankModel.{0} (PrimeFieldClosure p)) (κ : ℝ) (X : GeometricPoint2 p Ω j κ) (P : Orthogonal2), P.withinBounds j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : ApproximateWittAction X D c,
    ∃ m : AsympMonotone X P D, ∀ (x : B → ResidueClosureWittVectors p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (ratIndicator T) 0 a).mapEnd (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - AuxiliaryEstimate.relativeDimensionGain p j D d β) → (m.a.G.sub2 {d}).mapEnd (evaluate2 m.a.T x) ≤ m.lift (Y a)

section Structures
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : AffineWeightedSystem dep)
structure TranslatedFiltrationData (y : ι → ResidueClosureWittVectors S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, FiniteRankModel.size2 (S.X.M S.P ⊓ Y a ⊔ S.X.CoordPolynomial S.P) = FiniteRankModel.size2 (S.X.M S.P ⊓ S.X.Y 0 (ratIndicator (coordinatesOverSlots dep T)) 0 a ⊔ S.X.CoordPolynomial S.P)
  move : ∃ (x : CoordIndex dep → ResidueClosureWittVectors S.p) (e : CoordPolynomial (PrimeFieldClosure S.p) dep), IsTranslatedDualityElement S.h.π e y ∧ HasGradedWittApproximation S.linearSubstitution S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ coordinatesOverSlots dep T, (S.P.A + S.P.Δ - 3 - AuxiliaryEstimate.relativeDimensionGain S.p (coordLevel dep) S.linearSubstitution d β) →
      (S.m.a.G.sub2 {d}).mapEnd (evaluate2 S.m.a.T x) ≤ S.m.lift (Y a)
def IsTranslatedOrOriginalPair (Z : S.Ω.Sub Unit) (b : Submodule (PrimeFieldClosure S.p) (TruncatedDual S.p dep (PrimeFieldClosure S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (coordinatesOverSlots dep T).Nonempty ∧ TranslatedFiltrationData S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.CoordPolynomial S.P ∧
    b = truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N (translatedWeightAbove dep (PrimeFieldClosure S.p) y (indicatorWeight2 T) θ)) ∨ S.Pair Z b
end Structures

def translatedPairDistanceBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniformSystemBound dep (expandedGrowthError (o097893 dep) C₀) 1 fun S C => ∀ t, S.GoodDegreeBlock t C₀ → ∀ y T Y θ, (coordinatesOverSlots dep T).Nonempty → TranslatedFiltrationData S y T Y →
    ValuedLattice.dist2 (S.blockRelationSpace t (S.X.M S.P ⊓ Y ((coordinatesOverSlots dep T).card * S.P.A - θ) ⊔ S.X.CoordPolynomial S.P))
      (S.partner t (truncatedAnnihilator S.p dep (PrimeFieldClosure S.p) S.P.N (translatedWeightAbove dep (PrimeFieldClosure S.p) y (indicatorWeight2 T) θ))) ≤ C * S.P.ε * S.X.relativeMass S.P

def latticeExpressionComparisonBound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniformSystemBound dep (errorConstant (o097893 dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : LatticeExpression α),
    (x.everyAtom fun a => IsTranslatedOrOriginalPair S (Z a) (b a)) → (y.everyAtom fun a => IsTranslatedOrOriginalPair S (Z a) (b a)) →
    |ValuedLattice.rel (x.eval Z) (y.eval Z) - S.X.relativeMass S.P * (dimensionGain (x.eval b) (y.eval b) /
      Module.finrank (PrimeFieldClosure S.p) (TruncatedDual S.p dep (PrimeFieldClosure S.p) S.P.N))| ≤ C * (atomCount x + atomCount y) * S.P.ε * S.X.relativeMass S.P

def stageFrameInvariance : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → SampleDomain → ZMod (p ^ n)) (w : G.IsPlaneNorm dep → A → ResidueClosureWittVectors p) (Z' : A' → SampleDomain → ZMod (p ^ n))
  (w' : G.IsPlaneNorm dep → A' → ResidueClosureWittVectors p) (x : LatticeExpression (G.StageDatum dep (ι → ResidueClosureWittVectors p))), AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => Z α ω) →
    IsFrame2 (Matrix.of w) → Uniform2 (fun ω α => Z' α ω) → IsFrame2 (Matrix.of w') →
    ValuedLattice.val (x.eval (stageSubmodule2 ξ Z w σ)) = ValuedLattice.val (x.eval (stageSubmodule2 ξ Z' w' σ))

def gaussianWittActionApproximation : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.IsPlaneNorm dep → SampleDomain → ZMod (p ^ n))
  (s : Finset (ι → ResidueClosureWittVectors p)), p ≠ 2 → (∀ i, dep i ≤ n) → AuxiliaryEstimates ζ ξ κ l → Uniform2 (fun ω α => E α ω) →
    ∃ (d : GaussianFiltrationData ζ κ (coordLevel dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : ApproximateWittAction d.interp D c, ∀ y ∈ s, ∀ x, IsCompatibleOver D x y →
      ∀ (T : Finset (CoordIndex dep)) (a : ℝ), (d.interp.Y 0 (ratIndicator T) 0 a).mapEnd (u.U x).1 ≤
        stageSubmodule2 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), ratIndicator T, 0, a - c / (p : ℝ) ^ D⟩

def translatedPairDistanceReduction : Prop := uniformBlockDimensionEstimate → weightedRegionGrowthBound → weightedCountDimensionBound → translatedPairDistanceBound
def latticeExpressionComparisonReduction : Prop := generalPositionExistence → translatedPairDistanceBound → growthPairDistanceBound → offsetPairDistanceBound → uniformBlockDimensionEstimate → totalDimensionEstimate → latticeExpressionComparisonBound
def ScaledWittComparisonReduction : Prop := wittDualityLiftingStatement → asymptoticWittTransportStatement → stageFrameInvariance → gaussianWittActionApproximation → latticeExpressionComparisonBound →
  scaledWittComparisonBound importedComparisonConstantDiagonal

end ArithmeticCore.NumberFields
