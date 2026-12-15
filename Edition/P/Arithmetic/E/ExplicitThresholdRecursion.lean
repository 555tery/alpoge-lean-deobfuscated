/- Reading edition
Defines factorial and power degree bounds, an exponential tower bound, and a recursively
iterated threshold function, then states that monotone growth functions satisfying several
hypotheses yield a sharp inequality at every level.
-/

module
public import P.Arithmetic.S.SharpInequalityFromUniformModelBounds
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

def factorialDegreeBound (d : ℕ) : ℕ := 6 * d * d.factorial ^ 2

def powerDegreeBound (d : ℕ) : ℕ := (factorialDegreeBound d + 1) ^ d

def combinedDegreeBound2 (d : ℕ) : ℕ := 2 * (d + 2 * factorialDegreeBound d + 2 * d + d * d + 1 + 3 * powerDegreeBound d)

def ackermannArgument (b : ℕ) : ℕ :=
  (b + 2) ^ (b + 2) * (2 + 2 * combinedDegreeBound2 b + powerDegreeBound b) + combinedDegreeBound2 b + powerDegreeBound b + 2 * b

def expTower : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ expTower k

def towerBound2 (b : ℕ) : ℕ := expTower (b + 16)

def cumulativeComplexityBound (ackermannBound2 : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (ackermannBound2 (ackermannArgument i) + towerBound2 i + 100 * (i + 1) ^ 5)

def recursiveThreshold (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => dyadicThreshold (G b) (2 * recursiveThreshold G dyadicThreshold s (G^[4] b)) + 4 * recursiveThreshold G dyadicThreshold s (G^[4] b) + 2 * G (G b)

def finalThreshold (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := recursiveThreshold G dyadicThreshold d (d + 2 * n + 5)

def explicitThreshold (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finalThreshold (cumulativeComplexityBound ackermannBound2) (fun b m => 2 * ArithmeticCore.UniformSelection.Height4.rescaledThreshold ackermannArgument dyadicThreshold b m) d n

open ArithmeticCore.UniformSelection.PolyNorms in
def SharpInequalityAllLevels : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    BoundedRelationDescent G → HeightGrowthStatement G → RestrictedCoordinateHeightBound G → SmallRelationOrModel G → TangentMinorHeightBound d G dyadicThreshold → GlobalOrbitDeterminantBound → OrbitValueInvariance →
    ∀ n : ℕ, StatementData.SharpInequalityAt2 d (1 / (n + 1)) (finalThreshold G dyadicThreshold d n)

def RationalPairAbove (G₀ : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

end ArithmeticCore.UniformSelection.ExplicitInequalities2
