/- Reading edition
Derives positivity of the rule system dimension, its upper bound m, and lower bounds on
the stage scale 100m³ from the stage hypotheses.
-/

import P.Arithmetic.I.InfiniteDepthScalingLawRequirements
import P.Arithmetic.L.LiftedRuleEstimateSpecifications
import P.Arithmetic.G.GaussianMomentDegreeConstant
import P.Auxiliary.G.GaussianFiltrationModelAxioms
import P.CoordinateModels.E.EventualSpreadLevelWitnesses

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible
    ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem stageHypotheses_bounds {T : RuleSystem} {s : CoordinateModels.InfiniteDepthScaling} {m : ℕ} (hyp :
    LiftedConstraints.satisfiesStageHypotheses T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have hmLeCube : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

end ArithmeticCore.E.InfiniteDepthScaling
