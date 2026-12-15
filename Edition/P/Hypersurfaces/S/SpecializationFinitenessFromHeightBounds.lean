/- Reading edition
Combines a height finiteness criterion, a weighted simplex result and polynomial
evaluation bounds to establish the specialization conclusion, treating zero and positive
dimensions separately.
-/

import P.Hypersurfaces.F.FrameHeightBoundProof

open MvPolynomial ArithmeticCore ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Hyperbolic2

namespace SmoothHypersurfaces2

theorem specialization_of_height_finiteness : ImportedLogarithmicSpecialAck.FiniteIntegralRatioImage → weightedSimplex → BoundaryModelHeightBound → ValuationFrameSpecialization := by
  intro bounds_pull hFlatRep hbMem K ι _ _ _ s p m x ψ τ f hNormSmul chart_reciprocal_coord ind hAtZero3 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, hPiNeZero3, hπ, w0, alt, one_le_valuation_unit_div_pow, -⟩ := hbMem K ι s x ψ hNormSmul chart_reciprocal_coord
  obtain ⟨e, q, c, c0, hq⟩ := hXLe2.forms2 Y.x_zero Y.auxProof fun i => f * one2 τ i
  obtain ⟨G, g, -, hStepAux5, h⟩ := bounds_pull ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (hXLe2.eval2 hFlatRep w0 alt p0 ind hAtZero3 fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := hXLe2.pull hPiNeZero3 hπ c0 hAtZero3 (fun i => (hq i).2) hStepAux5
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, hWitness⟩
  obtain ⟨t1, t2, hEstimate13, zilber_pink_of_orthogonal_to_both, all_statements_of_orthogonal_to_both⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, hEstimate13, one_le_valuation_unit_div_pow F T y on good, fun i => by rw [hWitness, all_statements_of_orthogonal_to_both, div_mul_cancel₀ _ zilber_pink_of_orthogonal_to_both]⟩

end SmoothHypersurfaces2
