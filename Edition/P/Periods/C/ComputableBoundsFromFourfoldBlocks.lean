/- Reading edition
Constructs a computable bound for polarized complex structures satisfying the prescribed
condition on four identical diagonal blocks.
-/

import P.AdditionalResults.S.SaturationOfBoundedTraceSpans
import P.Periods.P.PolarizationAdjointsAndPositiveTrace
import P.Periods.B.BlockPolarizationsAndCentralizerBounds
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Matrix WeilHeight Module

theorem generatedBySmallTrace_of_finite : SmallTraceGenerationBound := by
  refine ⟨traceGenerationBound, by unfold traceGenerationBound; fun_prop, fun κ _ _ j E N hN h hF T hT => ?_⟩
  obtain ⟨_, hs⟩ := h.exists_adjoint_star_ring
  let i : endomorphismRing j →ₗ[ℤ] Matrix κ κ ℤ := (endomorphismRing j).subtype.toAddMonoidHom.toIntLinearMap
  have hi : Function.Injective i := Subtype.val_injective
  have : Module.Finite ℤ (endomorphismRing j) := .of_injective i hi
  have : Module.IsTorsionFree ℤ (endomorphismRing j) := hi.moduleIsTorsionFree i (map_smul i)
  obtain ⟨n, hn, hx⟩ := (hF.hermitian_finiteness_bound h hs).exists_nsmul_mem (h.is_positive_submultiplicative_trace hs) (by simpa using hN)
    ((LinearMap.finrank_le_finrank_of_injective hi).trans (by
      rw [finrank_matrix, finrank_self, mul_one, sq]
      exact Nat.mul_le_mul hN hN)) ⟨T, hT⟩
  refine ⟨n, hn, ?_⟩
  have := AddSubgroup.mem_map_of_mem (endomorphismRing j).subtype.toAddMonoidHom hx
  rw [AddMonoidHom.map_closure] at this
  refine AddSubgroup.closure_mono ?_ this
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y.2, le_of_eq_of_le ?_ hy⟩
  change (y.1 * (E⁻¹ * y.1ᵀ * E)).trace = ((star y).1 * y.1).trace
  rw [mul_assoc, ← hs, nonsing_inv_mul_cancel_left _ _ h.detIsUnit, trace_mul_comm]

end PeriodLatticeRealization
