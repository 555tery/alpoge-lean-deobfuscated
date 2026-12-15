/- Reading edition
Defines the implication from height convergence, height comparison, the torsion criterion
and the large-curve bound to the global lower bound, and shows it yields the extension
statement for large curves.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

@[expose] public section

namespace ArithmeticResults

def ExtendLargeCurveBoundFromConvergence : Prop :=
  CanonicalHeightConvergence → CanonicalNaiveHeightComparison → CanonicalHeightZeroIffTorsion →
      LargeCurveCanonicalHeightBound → CanonicalHeightLowerBound2

theorem extend_large_curve_bound_of_convergence (hL : CanonicalHeightConvergence) (h : ExtendLargeCurveBoundFromConvergence) :
    ExtendLargeCurveHeightBound :=
  fun hC hDataZ hPrimeBound8 ↦ h hL hC hDataZ hPrimeBound8

end ArithmeticResults
