/- Reading edition
Defines conditions bounding normalized heights at rule pieces, forcing positivity of the
scale from a prime bound, and preserving computability of a derived constant.
-/

import P.Arithmetic.R.RuleComparisonBoundStatements

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory

def rulePieceHeightRatioBounds : Prop := ∀ (T : ArithmeticCore.RuleSystem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V →
    T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.WellFormed → 0 < J → ArithmeticCore.E.AdmissibleCoordinates T Q J q y e → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    0 ≤ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J ∧ ArithmeticCore.integerLogHeight (y r.z f.ϖ) / J ≤ 1

def scalePosOfPrimeUpperBound : Prop := ∀ (q : ℕ) (J : ℝ), q.Prime → 0 ≤ J → (q : ℝ) ≤ 2 * J ^ 10 → 0 < J

def importedConstantMComputability : Prop := ∀ D P : ℕ → ℕ, Computable D → Computable P →
    Computable (ArithmeticCore.E.importedConstantM D P)

end ArithmeticCore.E.LiftedConstraints
