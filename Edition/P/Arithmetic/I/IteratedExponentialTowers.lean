/- Reading edition
Defines the k-fold iterated base-two exponential of b+1, its three, four, eight and sixty
fold specializations, and a summed growth function used to form an explicit threshold.
-/

module
public import P.Arithmetic.E.ExplicitThresholdRecursion

@[expose] public section

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2

def iteratedExp (k b : ℕ) : ℕ := (fun x => 2 ^ x)^[k] (b + 1)

def expTower3 (b : ℕ) : ℕ := iteratedExp 3 b
def expTower8 (b : ℕ) : ℕ := iteratedExp 8 b
def expTower60 (b : ℕ) : ℕ := iteratedExp 60 b
def expTower4 (b : ℕ) : ℕ := iteratedExp 4 b

def combinedGrowth (ackermannBound2 : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (b + 1), (ackermannBound2 (ackermannArgument i) + expTower60 i + expTower4 i + towerBound2 i + 100 * (i + 1) ^ 5)

def explicitThresholdTower (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  finalThreshold (combinedGrowth ackermannBound2) (fun b m => 2 * ArithmeticCore.UniformSelection.Height4.rescaledThreshold ackermannArgument dyadicThreshold b m) d n

end ArithmeticCore.UniformSelection.ExplicitInequalities2
