/- Reading edition
Defines propositions for finitely generated domains over a field. The integral closure in
a finite extension of the fraction field is finite, and when finite it is Noetherian,
integrally closed, and has that fraction field.
-/

module
public import Mathlib

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

def integralClosureFiniteStatement : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L)

def integralClosureNormalOfFiniteStatement : Prop :=
  ∀ (k S K L : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) →
      IsNoetherianRing (integralClosure S L) ∧ IsIntegrallyClosed (integralClosure S L) ∧
        IsFractionRing (integralClosure S L) L

def integralClosureFiniteNormalStatement : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) ∧ IsNoetherianRing (integralClosure S L) ∧
      IsIntegrallyClosed (integralClosure S L) ∧ IsFractionRing (integralClosure S L) L

end ArithmeticCore.AbelianHeights2.Growth4
