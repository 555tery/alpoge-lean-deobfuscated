/- Reading edition
Defines counting bounds for consecutive powerful numbers and finiteness of cube-full pairs
two apart, together with reductions using quadratic equations and arithmetic inequalities.
-/

module
public import P.Arithmetic.S.SquarefreeGapAndPrimePowerFunctions
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances

open StatementData ArithmeticResults

def ConsecutivePowerfulCountBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
    ({n : ℕ | 1 ≤ n ∧ n ≤ x ∧ IsPowerful2 n ∧ IsPowerful2 (n + 1)}.ncard : ℝ) ≤ C * (x : ℝ) ^ ε

def CubeFullPairsGapTwoFinite : Prop := {n : ℕ | IsKFull 3 n ∧ IsKFull 3 (n + 2)}.Finite

def PowerfulSquareCubeDecomposition : Prop := ∀ n : ℕ, IsPowerful2 n → ∃ a b : ℕ, n = a ^ 2 * b ^ 3

def CubicCoeffPellDoubling : Prop :=
  ∀ a b c d a' c' : ℕ, 0 < a → 0 < b → 0 < d → d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1 →
    d ^ 3 * c' ^ 2 = b ^ 3 * a' ^ 2 + 1 → a < a' → 2 * a ≤ a'

def CubicCoeffPellCountBound : Prop :=
  ∀ b d X : ℕ, 0 < b → 0 < d →
    {a : ℕ | 1 ≤ a ∧ a ≤ X ∧ ∃ c : ℕ, d ^ 3 * c ^ 2 = b ^ 3 * a ^ 2 + 1}.ncard ≤
      Nat.log 2 X + 1

def PellDoublingToCountBound : Prop := CubicCoeffPellDoubling → CubicCoeffPellCountBound

def AbcCubeBaseProductBound : Prop :=
  ∀ ε K : ℝ, 0 < ε → AbcInequalityAt ε K → ∀ n a b c d : ℕ, 0 < n → n = a ^ 2 * b ^ 3 →
    n + 1 = c ^ 2 * d ^ 3 → ((b * d : ℕ) : ℝ) ^ ((1 + ε) / 2) ≤ K * ((n + 1 : ℕ) : ℝ) ^ ε

def AbcToConsecutivePowerfulCount : Prop :=
  PowerfulSquareCubeDecomposition → CubicCoeffPellCountBound → AbcCubeBaseProductBound → ExplicitEstimateStatements → ConsecutivePowerfulCountBound

def FullNumberBoundToCubeFullFiniteness : Prop := (∃ K, WeightedFullTripleInequalityAt (1 / 10) K) → CubeFullPairsGapTwoFinite

end ArithmeticCore.ExplicitTowerInstances
