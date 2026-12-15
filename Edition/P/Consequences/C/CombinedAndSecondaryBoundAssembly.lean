/- Reading edition
Combines divisibility and Tamagawa estimates for the conditional Szpiro bounds. A second
argument uses both conductor divisibilities for a modular parametrization bound
conditional on modularity and abc.
-/

module
public import P.Consequences.I.InvariantSizeRootAndConductorBounds
public import P.Consequences.S.SizeRootMonotonicityAndDegreeAssembly

public section

namespace ArithmeticResults

theorem szpiro_bounds_of_divisibility_and_tamagawa (hdvd : PositiveConductorAndWeightedRadicalDvd) (hBounds10 : TamagawaDivisorBound) :
    AbcCurveSizeBounds :=
  conductor_bound_of_abc_and_divisibility hdvd hBounds10

theorem modular_fiber_bound_of_conductor_divisibilities (hdvd : PositiveConductorAndWeightedRadicalDvd) (hDvd8 : ConductorDivides1728WeightedRadical) :
    ConditionalModularFiberBound :=
  modular_degree_size_root_assembly hdvd hDvd8

end ArithmeticResults
