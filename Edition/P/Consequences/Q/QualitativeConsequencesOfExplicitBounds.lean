/- Reading edition
Extracts existential polynomial and sequence bounds from explicit witnesses and defines
implications connecting quantitative arithmetic and geometric estimates to their
qualitative conclusions.
-/

module
public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.P.PlanarRationalDistanceSetBounds
public import P.Consequences.E.ExtendedSquareAndUnitValueStatements

@[expose] public section

namespace ArithmeticResults.HomogeneousMap

open AuxiliaryLemmas

theorem exists_square_rigidity_bound {M : ℕ} (h : EventualConsecutiveSquares M) : SquaresSecondDifferenceRigidity := ⟨M, h⟩

theorem exists_monic_powerful_bound {M : ℕ → ℕ} (h : MonicPowerfulValueObstruction M) : NoLongPowerfulValueRuns :=
  fun r hr => ⟨M r, h r hr⟩

theorem exists_monic_power_rigidity_bound {M : ℕ → ℕ} (h : MonicPowerValueRigidity M) : PerfectPowerValuesRigidity :=
  fun r hr => ⟨M r, h r hr⟩

theorem exists_separable_square_bound {M : ℕ → ℕ} (h : SeparableSquareValueObstruction M) :
    DiscriminantIdealSquareCriterion.SeparableSquareRunBound :=
  fun r hr => ⟨M r, h r hr⟩

theorem exists_nonsquare_value_bound {M : ℕ → ℕ} (h : NonsquareValueObstruction M) :
    DiscriminantIdealSquareCriterion.NonsquarePolynomialSquareRunBound :=
  fun r => ⟨M r, fun f hf hr => h r f hf hr⟩

theorem exists_cubic_progression_bound {M : ℕ} (h : CubicSquareProgressionObstruction M) :
    DiscriminantIdealSquareCriterion.CubicSquareProgressionBound := ⟨M, h⟩

def FieldBoundConsequences : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ),
    (FixedFieldPrimitivePrimeBound F B → EventualPrimitiveDivisors F) ∧
      (FixedFieldSimplePrimitiveBound F B → EventualSimplePrimitiveDivisors F)) ∧
    ∀ B, IntegerOrbitPrimitivePrimeBound B → IntegerOrbitPrimitiveDivisors

def LineCircleBoundConsequences : Prop :=
  ∀ B, (LineDistancePropagation B → EuclideanLineOutlierBound) ∧ (CircleDistancePropagation B → EuclideanCircleOutlierBound)

def CountAndVanishingConsequences : Prop :=
  ∀ B, (FewOutliersOrBoundedCardinality B → RationalDistanceConcentration) ∧ (BoundedDegreeVanishingPolynomial B →
      RationalDistanceSetsAlgebraic)

theorem distance_dichotomy_of_strong_bound {B : ℕ → ℕ} (h : BoundedOutliersOrBoundedDistances B) :
    FewOutliersOrBoundedDistances B :=
  fun g S p hp => (h g S p hp).imp_left fun ⟨Γ, h₁, h₂, _⟩ => ⟨Γ, h₁, h₂⟩

def PlaneDistanceBoundConsequences : Prop :=
  ∀ B, (FewOutliersOrBoundedDistances B → RationalDistanceConcentration) ∧ (UniformPorosityBound B → RationalDistanceSetsNotDense) ∧
    (DistancesBoundedOffLineOrCircle B → EuclideanInfiniteLineOrCircle)

def FourPointBoundConsequences : Prop :=
  (∀ B, (RationalFourPointExceptionalBound B → FourPointRationalLocus) ∧ (RealFourPointExceptionalBound B → FourPointRealLocus)) ∧
    ∀ b, UnitSquareExceptionalBound b → UnitSquareRationalDistanceLocus

end ArithmeticResults.HomogeneousMap
