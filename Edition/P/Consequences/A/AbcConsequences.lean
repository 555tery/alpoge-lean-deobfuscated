/- Reading edition
Derives classical consequences of the abc conjecture, including Hall type bounds,
primitive radical bounds, invariant bounds, Szpiro type inequalities and finiteness for
bounded radical invariants.
-/

module
public import P.Consequences.A.AbcConsequencesHallSzpiroFiniteness
public import P.Consequences.A.AbcBoundForIntegerTriples
public import P.Consequences.C.CubeSquareRadicalPowerBound
public import P.Consequences.H.HallBoundFromPowerEstimates
public import P.Consequences.W.WeightedRadicalBoundFromScaledAbc
public import P.Consequences.P.PrimitiveBoundFromRadicalPowers
public import P.Consequences.M.MinimalModelCommonScale
public import P.Consequences.W.WeightedRadicalToInvariantPower
public import P.Consequences.S.SzpiroInvariantsFromInvariantPowers
public import P.Consequences.D.DiscriminantBoundFromInvariantBound
public import P.Consequences.I.InvariantBoundToFiniteness
public import P.Consequences.C.ConductorHeightBound

@[expose] public section

namespace ArithmeticResults

theorem abc_implies_hall : AbcImpliesHall :=
  abc_implies_hall2 abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_radical_power_bound hall_power_bounds_imply_hall

theorem abc_implies_primitive_radical_bound : AbcImpliesPrimitiveRadicalBound :=
  abc_implies_primitive_radical_bound2 abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_implies_radical_bound radical_powers_imply_primitive_bound

theorem abc_implies_invariant_bound : AbcImpliesInvariantBound :=
  abc_implies_invariant_bound2 abc_bound_implies_gcd_scaled_bound gcd_scaled_abc_implies_radical_bound minimal_model_common_scale_bound
    invariant_power_of_radical_power invariant_powers_imply_szpiro_invariants

theorem abc_implies_szpiro : AbcImpliesSzpiro :=
  abc_implies_szpiro2 abc_implies_invariant_bound invariant_bound_implies_discriminant_bound

theorem abc_implies_bounded_radical_finite : StatementData.AbcConjecture → BoundedRadicalInvariantFiniteness :=
  abc_implies_bounded_radical_finiteness abc_implies_invariant_bound invariant_bound_implies_finiteness

end ArithmeticResults
