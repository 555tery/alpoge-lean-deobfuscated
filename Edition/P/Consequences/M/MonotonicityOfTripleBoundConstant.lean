/- Reading edition
Shows that a bound on integer triples with parameter ε remains valid when its
multiplicative constant K is increased.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

theorem triple_bound_mono_const : NaturalInequalityMonotone := by
  intro ε K K' hK h a b c ha hb hab hc
  exact (h a b c ha hb hab hc).trans (mul_le_mul_of_nonneg_right hK (by positivity))

end ArithmeticResults
