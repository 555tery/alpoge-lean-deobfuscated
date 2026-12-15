/- Reading edition
Identify the height, place and genus conventions for plane models. The last equality
checks the type of the imported bound.
-/

import Statements.MordellPlaneCurves
import P.ExplicitBounds.P.PlaneCurveHeightOfGenusAtLeastTwo

theorem MordellCurvesProof.definitions_eq :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.StatementData.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.ArithmeticCore.PlaneModel2.AlgNumbers ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.ArithmeticCore.PlaneModel2.FunctionFieldPlace ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.ArithmeticCore.PlaneModel2.Genus2 ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.ArithmeticCore.PlaneModel2.IrreducibleWithGenusAtLeastTwo :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MordellCurvesProof.target_matches :
    MordellPlaneCurves.Statement = (type_of% @ArithBounds.EffectiveMordell2.plane_curve_max_height_bound) :=
  rfl

theorem MordellCurvesProof.published_result : MordellPlaneCurves.Statement :=
  @ArithBounds.EffectiveMordell2.plane_curve_max_height_bound
