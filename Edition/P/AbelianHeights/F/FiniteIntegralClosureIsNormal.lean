/- Reading edition
Shows that if the integral closure of a finitely generated domain in a finite extension of
its fraction field is finite, then it is Noetherian, integrally closed, and has that
extension as fraction field.
-/

module
public import P.AbelianHeights.I.IntegralClosureFinitenessStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem integral_closure_normal_of_finite : integralClosureNormalOfFiniteStatement := by
  intro k S K L _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  exact ⟨IsNoetherianRing.of_finite S _, integralClosure.isIntegrallyClosedOfFiniteExtension K,
    integralClosure.isFractionRing_of_finite_extension K L⟩

end ArithmeticCore.AbelianHeights2.Growth4
