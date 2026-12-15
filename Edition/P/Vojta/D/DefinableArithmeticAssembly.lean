/- Reading edition
Combines definable field element data, scalar multiplication, refinement and height
estimates with frame tools to prove the definable arithmetic statement.
-/

import P.Vojta.D.DefinableFrameAndLinearAlgebraTools
namespace ArithmeticCore.Vojta

theorem definable_arithmetic_statement_holds : DefinableArithmeticStatement := fun hCMul hD hT hNatDegEq hRefinement hPD hHeightEstimates hK =>
  { toDefinableFieldElements := hK
    inverse4 := fun hC => DefinableFrameTools.exists_bounded_genus hPD hC
    zero := fun hC => DefinableFrameTools.definableFunction_zero hT hK hC
    one := fun hC => DefinableFrameTools.definable_one4 hT hK hC
    nat := fun hC ofFunction => DefinableFrameTools.definableFunction_natCast hT hK hC ofFunction
    sub := fun hC hφ hψ => DefinableFrameTools.definableFunction_sub hT hK hC hφ hψ
    div := fun hC hφ hψ => DefinableFrameTools.definableFunction_div hT hK hC hφ hψ
    smul := fun hC ha hφ => DefinableFrameTools.definableFunction_smul hT hK hC ha hφ
    pow := fun hC hφ ofFunction => DefinableFrameTools.definableFunction_pow hD hT hK hNatDegEq hC hφ ofFunction
    zpow := fun hC hφ ofFunction => DefinableFrameTools.definableFunction_zpow hD hT hK hNatDegEq hC hφ ofFunction
    sum := fun hC hIndexJ hφ => DefinableFrameTools.definableFunction_sum hD hT hK hNatDegEq hC hIndexJ hφ
    prod := fun hC hIndexJ hφ => DefinableFrameTools.definableFunction_prod hD hT hK hNatDegEq hC hIndexJ hφ
    coordinateForm := fun hC initialExponent hφ hψ hy => DefinableFrameTools.definableFunction_aeval_gridPoly hD hT hK hNatDegEq hC initialExponent hφ hψ hy
    forallScalar := fun e hC tensor_map_ringHom hb h => DefinableFrameTools.definable_exists_bounded_degree hK e hC tensor_map_ringHom hb h
    existsScalar := fun e hC tensor_map_ringHom hb h => DefinableFrameTools.definable_forall_bounded_degree hD hK e hC tensor_map_ringHom hb h
    exists_dualising_nodal_derivation2 := fun hC hX hφ => DefinableFrameTools.definable_derivative hD hT hK hNatDegEq hRefinement hPD hHeightEstimates hC hX hφ
    shiftChain := fun e hC tensor_map_ringHom hb h => DefinableFrameTools.exists_frame_definable hD hK hCMul hRefinement e hC tensor_map_ringHom hb h
    indep := fun hC hIndexJ hφ => DefinableFrameTools.definable_linearIndependent2 hD hT hK hNatDegEq hC hIndexJ hφ
    span := fun hC hIndexJ hφ hψ => DefinableFrameTools.definable_mem_span hD hT hK hNatDegEq hC hIndexJ hφ hψ }

end ArithmeticCore.Vojta
