/- Reading edition
Defines eventual transfer hypotheses for rational lifts of bounded inputs, approximate
prime shifts, uniform coordinate approximations, and box law lifts with linear bounds.
-/

module
public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
public import P.Arithmetic.E.ExplicitScaleFilterEstimates
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.canTransfer.logT]
open MetricCone
variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)
def _root_.ArithmeticCore.canTransfer.HasBoundedInputLifts (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (V : SampleDomain →
    ℤ), SizeParams s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ GoodApprox 𝒮 (s.invLogPow a) (s.invLogPow a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.ArithmeticCore.canTransfer.ExplicitAbc (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p => ∃ yo,
      TaggedSlotIndex (𝒮 p).T j (s.invLogPow a * s.lam) yo ∧
    ApproxPrimeShift (𝒮 p).T s j (s.invLogPow a * s.lam) (s.budget n C₀ (ex n j)) yo ∧
    dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo (coord2 (s.budget n C₀ (ex n j + 1)) l))) ≤ s.invLogPow a * s.lam
def _root_.ArithmeticCore.canTransfer.HasUniformCoordinateApproximation (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p => ∃ yh,
      TowerSandwichBounds (𝒮 p).T j (s.invLogPow a * s.lam) yh ∧
    ∀ E, PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yh E)) ≤ s.invLogPow a * s.lam
def _root_.ArithmeticCore.canTransfer.FourPointHypotheses (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    GoodApprox 𝒮 (s.invLogPow a) (s.invLogPow a * s.lam) y (fun p => (𝒮 p).T.q j) (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.ArithmeticCore.canTransfer.HasLinearBoxLiftBound (C₁ : ℝ) (j a c : ℕ) : Prop :=
    ∀ᶠ s : Sc in ArithmeticCore.canTransfer.scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ),
    10 * s.logSizeBound n C₀ ≤ z →
  z ≤ C₁ * s.J → HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invLogPow a) (s.residueRatio * j * z + s.lam ^ c)
end AuxiliaryTheory.PrimeCoordinates
