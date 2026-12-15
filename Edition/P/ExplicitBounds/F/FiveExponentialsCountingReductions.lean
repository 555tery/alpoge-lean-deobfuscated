/- Reading edition
Proves computability of the five exponentials constant and combines a projective
hypothesis with established ingredients to derive two counting statements.
-/

import P.ExplicitBounds.C.ComputableTowerCountingBounds
import P.ExplicitBounds.F.FiveExponentialCountingAssembly
import P.ExplicitBounds.B.BoundedIntegerPolynomialClosure

namespace ArithBounds.CountingFieldsBounds2.TowerConstants2

theorem five_exponentials_constant_computable : Computable₂ fiveLevelFieldCountConstant :=
  ((tower_primrec2 5).comp (Primrec.nat_mul.comp
    (UniformCountConsequences.primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 7)
      (UniformCountConsequences.primrec_nat_pow.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4)) (Primrec.const
          4))))
    (UniformCountConsequences.primrec_nat_pow.comp (Primrec.succ.comp Primrec.snd) (Primrec.const 6)))).to_comp

theorem all_counts_of_projective_input (hProjectiveInput2 : ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    CountingFieldsBounds2.UniformFieldAndTorsionBounds sixfoldTowerBound :=
  all_counts_with_towerConst EffectiveChain.polynomial_bound_properties_hold2 hProjectiveInput2

theorem five_counts_of_projective_input (hProjectiveInput2 : ProjectiveEstimates.LevelBounds.LevelBoundsAllLevels) :
    FiveLevelFieldAndTorsionBounds :=
  five_exp_counts_of_ingredients (bounds_of_polynomial_bound_properties EffectiveChain.polynomial_bound_properties_hold2)
      auxiliary_parameter_estimates hProjectiveInput2

end ArithBounds.CountingFieldsBounds2.TowerConstants2
