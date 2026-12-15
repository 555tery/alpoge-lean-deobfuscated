/- Reading edition
Combines the closure, remainder, root, encoding, spanning, tangent, integral, generator
and standard locus results to derive the forward step definability statement for the four
point hypotheses.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian

theorem four_point_definability_of_parts (additionLawsExistIff : specialisationClosure) (remainder :
    monicRootRemainderCriterion) (roots : rootCriterionGivesDefinable) (encoding : coefficientEncodingSpec)
    (spanning : regularSpanningDefinable) (hSpanInput : tangentRelationDefinable) (integral : integralEquationDefinable)
    (clause : integralityAssembly) (witness : generatorAssembly) (standard_relations_definable :
        standardRelationsDefinable) (valid : standardLocusAssembly) :
    ArithmeticCore.V.FourPointHypotheses.definabilityFromForwardStep := fun a G G' h =>
  ⟨witness additionLawsExistIff encoding spanning (clause additionLawsExistIff (roots remainder) hSpanInput integral) a G G' h,
    valid (roots remainder) standard_relations_definable a G G' h⟩

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
