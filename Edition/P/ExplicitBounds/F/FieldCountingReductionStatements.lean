/- Reading edition
Defines implications connecting core field counts, restricted ramification, discriminant
multiplicity, nearly linear counts, index-sensitive counts, power classes and class group
torsion.
-/

import P.Arithmetic.D.DiscriminantAndTorsionCountingBounds

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2.FieldCountReductions
open ArithmeticCore ArithmeticCore.Variants2 ArithmeticCore.Variants2.ExplicitConstants2
    ArithmeticCore.Variants2.ExplicitConstants2.Torsion2 CountingFields2

def UnramifiedOutsideFromCore : Prop :=
  ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.discrDvdPow → BoundedDiscriminantSupportCount C → FieldsUnramifiedOutsideBound
      (supportCountConstant C)

def MultiplicityFromUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, FieldsUnramifiedOutsideBound C → DiscriminantMultiplicityBound C

def NearlyLinearFromMultiplicity : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityBound C → NearlyLinearFieldCountBound C

def MalleUpperFromUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.RamifiedPrimeHasIndexPowerDivisor → FieldsUnramifiedOutsideBound C →
      MalleFieldCountBound
      C

def PowerClassesFromUnramifiedOutside : Prop := ∀ C : ℕ → ℕ → ℕ, FieldCounting.DiscriminantTools.RootExtensionDiscriminantSupport →
    FieldCounting.DiscriminantTools.RadicalClassesPerExtensionBound →
  FieldsUnramifiedOutsideBound C → ValuationRestrictedPowerClassBound (powerClassCountConstant C)

def ClassGroupTorsionFromPowerClasses : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, ValuationRestrictedPowerClassBound C → ClassGroupTorsionBound C

end ArithBounds.CountingFieldsBounds2.FieldCountReductions
