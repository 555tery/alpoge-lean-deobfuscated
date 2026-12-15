/- Reading edition
Defines explicit constants for degree bounds depending only on the level and formulates
their derivation from arithmetic estimates and their computability.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds
public import P.Consequences.S.SzpiroHallHeightConjectureForms

@[expose] public section

namespace ArithmeticResults

open StatementData Real

def levelDegreeConstant (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def explicitLevelDegreeConstant (K : ℕ → ℕ) : ℕ → ℕ := levelDegreeConstant explicitPeriodMultiplierConstant
    explicitPeterssonConstant (sizeConstant2 K)

def NaturalAbcImpliesLevelDegreeBound : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, AbcInequalityAt (1 / ((n : ℝ) + 1)) (K n)) → LevelOnlyDegreeBound (explicitLevelDegreeConstant K)

def LevelDegreeBoundOfAuxiliaryBounds : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), WeierstrassLFunction → WeierstrassCoefficientBound → weightedRadicalDividesLevel →
      GammaZeroPeriodMultiplierBound c →
    fiberDegreeCovolumeBound → PeterssonBoundWithConstant P → PeriodCovolumeLowerBound → CurveSizeRadicalBound S →
      LevelOnlyDegreeBound (levelDegreeConstant c P S)

def DegreeConstantsComputable : Prop :=
  Computable doubleSuccPowTwoPowSucc ∧ Computable explicitPeterssonConstant ∧ Computable explicitDegreeBoundConstant ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (explicitLevelDegreeConstant K)

end ArithmeticResults
