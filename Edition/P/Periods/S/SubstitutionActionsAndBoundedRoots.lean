/- Reading edition
Specifies when a finite set of substitutions represents exactly the restricted
automorphism actions and defines algebraic numbers witnessed by bounded integer
polynomials.
-/

import P.ExplicitBounds.A.AffineChartsAndArithmeticPoints
import P.ExplicitBounds.C.ComputabilityRulesAndIntegerEnumeration
import P.Periods.F.FinitePeriodCertificateTests

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

structure IsGaloisEmbedding2 {s : ℕ} {f : Fin (s + 1) → ℤ} (Z : Finset (CompanionAlgebra f)) (φ : CompanionAlgebra f →+* AlgebraicClosureRat) :
    Prop where
  injective : Function.Injective φ
  restrict : ∀ γ : RingAut AlgebraicClosureRat, ∃ r ∈ Z, ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)
  extend : ∀ r ∈ Z, quadratic_packing_normal_form r (companionRoot f) = r ∧ ∃ γ : RingAut AlgebraicClosureRat, ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)

def IsHeightBounded2 (H : ℕ) (z : AlgebraicClosureRat) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧ (∀ i, (P.coeff i).natAbs ≤ H) ∧
    Polynomial.aeval z P = 0

end Reduction24.PeriodEncodingEnumeration
