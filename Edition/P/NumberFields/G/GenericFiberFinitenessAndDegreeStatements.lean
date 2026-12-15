/- Reading edition
States finite basicness and integer step bounds away from specified points, and expresses
the generic fiber degree at adapted points through evaluated section weights.
-/

import P.NumberFields.R.RelativeHeightAndFiberEstimateStatements

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
    ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

def GenericFiberFiniteIntegerStep : Prop :=
  ∀ (A : LocalExpansionData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.SaturatedFiltration k R H N z)
      (s : A.CoordPolynomial),
      (∀ v, s ≠ N v) →
    A.isFiniteBasic (C.eval2 s) ∧ LocalModels.IsIntegerStep (C.eval2 s) (k * R)

def GenericFiberDegreeSum : Prop :=
  ∀ (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) (p : A.F × A.F), E.IsAdapted p →
    A.D (E.eval2 p) = -∑ j ∈ Finset.range (2 * E.degree2), A.indexWeight ((E.product_le_sections (j + 1)).map (evalRow p (j + 1)))

end ArithmeticCore.NumberFields.BoxEstimates.GenericFiberDegreeEstimates
