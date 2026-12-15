/- Reading edition
Identifies scaled evaluation of a lattice expression with evaluation of its lifted
constraints after substituting a Witt family vanishing at the origin.
-/

import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData
import P.Arithmetic.N.NaturalityOfScaledConstraintExpressions

namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)

variable {T : RuleSystem} {p : ℕ} [Fact p.Prime] {W : PrimeCoordinates.ResidueClosureModel p} {A : Type} [Fintype A]

theorem eval_scaled_eq_eval_up (ξ : WittFrameCombination W T.n) (Z : A → SampleDomain → ZMod (p ^ T.n))
    (w : G.IsPlaneNorm T.dep → A → ResidueClosureWittVectors p) (σ : ℝ) (s : InfiniteDepthScaling) (Y : T.V →
        T.ι → ResidueClosureWittVectors p) (hY : Y T.o = 0)
    (b : Bool) (x : LatticeExpression (Constraint T.ι T.V)) :
    evalScaledStage ξ Z w σ s Y x =
      ((up T s b x).map (G.StageDatum.map fun v : CoordinateFamily T => Y v.1)).eval (stageSubmodule2 ξ Z w σ) := by
  have hf : (fun v : CoordinateFamily T => Y v.1) 0 = 0 := hY
  unfold evalScaledStage up
  rw [map_compose]
  congr 2
  funext a
  exact (map_S_map_constraint s (fun v : CoordinateFamily T => Y v.1) hf (fun v => ((v, b) : CoordinateFamily T)) a).symm

end ArithmeticCore.NumberFields
