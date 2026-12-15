/- Reading edition
Combines uniform model bounds, a transfer hypothesis, and height growth estimates to
obtain the sharp inequality at error 1/(n + 1) with an explicit threshold.
-/

module
public import P.Arithmetic.U.UniformArithmeticBoundTransfers
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

namespace ArithmeticCore.UniformSelection.Height4
open ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

def TangentMinorBoundOfSize (size : ℕ → ℕ) : Prop :=
  ∀ (ackermannBound2 : ℕ → ℕ) (dyadicThreshold : ℕ → ℕ → ℕ), uniformModelTranslationBound ackermannBound2 dyadicThreshold → ∀ (d : ℕ) (G : ℕ → ℕ), (∀ b, ackermannBound2 (size b) ≤ G b) →
    TangentMinorHeightBound d G fun b m => 2 * rescaledThreshold size dyadicThreshold b m

theorem sharp_inequality_of_uniform_model {ackermannBound2 size G : ℕ → ℕ} {dyadicThreshold : ℕ → ℕ → ℕ} (hV : uniformModelTranslationBound ackermannBound2 dyadicThreshold) (hF : TangentMinorBoundOfSize size)
    (hS : SharpInequalityOfDescentBounds) (hG : Monotone G) (h₅ : ∀ b, 100 * (b + 1) ^ 5 ≤ G b) (hk : ∀ b, ackermannBound2 (size b) ≤ G b)
    (hD : BoundedRelationDescent G) (hDataZ : HeightGrowthStatement G) (hH : RestrictedCoordinateHeightBound G) (hA : SmallRelationOrModel G) (hP : GlobalOrbitDeterminantBound)
    (hX : OrbitValueInvariance) (hM : SumProductMonotone) (d n : ℕ) :
    StatementData.SharpInequalityAt2 d (1 / (n + 1)) (heightThreshold5 G (fun b m => 2 * rescaledThreshold size dyadicThreshold b m) d n) :=
  hS d G _ hG h₅ hD hDataZ hH hA (hF ackermannBound2 dyadicThreshold hV d G hk) hP hX hM n

end ArithmeticCore.UniformSelection.Height4
