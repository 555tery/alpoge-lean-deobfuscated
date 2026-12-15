/- Reading edition
Formulates a condition on return times of coordinatewise polynomial orbits to common zero
sets over individual fields and universally over characteristic zero fields.
-/

import P.AdditionalResults.O.OrbitZeroSetProgressionStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialOrbitReturns

def DynamicalMordellLang (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)),
  E291425.IsFiniteUnionOfProgressions {n | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n] (x i)) A = 0}

def DynamicalMordellLangCharZero : Prop := ∀ (k : Type) [Field k] [CharZero k], DynamicalMordellLang k

end PolynomialOrbitReturns
