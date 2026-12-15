/- Reading edition
Shows that every geometric point is fixed by all Galois automorphisms fixing a suitable
finite set of algebraic numbers pointwise.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.F.FiniteSupportOfGeometricPoints

namespace diagonalEqualizer.FixingAutomorphisms

open AbelianVarietyArithmetic Hypotheses Filter Topology Matrix CategoryTheory AlgebraicGeometry
variable {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {V : A.X.left.Opens}
open Limits TorsionInertia ComplexPoints TensorProduct ComplexUniformization
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_finite_set_fixing_point (P : Hypotheses.GeometricPoint2 A) : ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup K, (∀ z ∈ S, g.1 z = z) → g • P = P := by
  exact exists_finite_support_of_point P

end diagonalEqualizer.FixingAutomorphisms
