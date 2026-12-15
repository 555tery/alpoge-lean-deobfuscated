/- Reading edition
Defines conditional reductions for projective point counts and logarithmic discriminant
bounds, together with primitive recursiveness requirements for the explicit constants and
transformed bounds.
-/

module
public import P.Arithmetic.E.ExplicitArithmeticHeightInequalities
public import P.Arithmetic.E.ExplicitSexticDegreeBound
public import P.Arithmetic.D.DescentToGeneratedSubfield
public import P.Arithmetic.M.MinimalConjugateExistence
public import P.Arithmetic.P.PrimitiveElementAndDiscriminantCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2

open ArithmeticCore.UniformDegreeBound2

def UniformPointBoundReduction : Prop :=
  CountInvariantUnderConjugation → ExistsMinimalConjugate → CoefficientsDescendToSubfield → DescendedMapExists →
      BoundTransfersFromSubfield → DescendedMapIsMatched →
    MatchedGeneratedCountReduction

def NormalizedPointBoundTransfer : Prop := CountInvariantUnderConjugation → ExistsMinimalConjugate → MinimalMapCountReduction

def DiscriminantBoundReduction : Prop :=
  BoundedGeneratingSubset → BoundedPrimitiveCombination → FieldDiscriminantLePowerDiscriminant →
      PowerDiscriminantHeightBound → GeneratorDiscriminantBound sexticDegreeBound

def ExportedConstPrimrec : Prop := Primrec sexticDegreeBound

def PointBoundTransformPrimrec : Prop := ∀ B : ℕ → ℕ → ℕ, Primrec₂ B → Primrec₂ (cumulativePreperiodicBound B)

end ArithmeticCore.UniformDegreeBound2.ExplicitInequalities2
