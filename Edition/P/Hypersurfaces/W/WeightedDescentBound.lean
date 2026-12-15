/- Reading edition
Combines a dual bound with valuation and auxiliary descent hypotheses to obtain a weighted
descent estimate with constant 2cr².
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
import P.Hypersurfaces.G.GaloisTraceMatrixDescent
set_option autoImplicit false

namespace SmoothHypersurfaces2
open NumberField Module SmoothHypersurfaces2.GaloisTraceDescent

theorem weighted_bound_descent_step : ValuationIntegralityCriteria → TraceControlledMatrixSelection → TraceDualDenominatorBounds → TracePairingEmbeddingBound → QuantitativeMatrixDescent := by
  intro interleave2 hDistBound5 total_degree_aeval_le_sq ta n r
  obtain ⟨c, hc⟩ := hDistBound5 n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ is_galois_of_algebraic_alg_closed g b N B hr prodB hPos13 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [trace_mul_sum_eq_sum_galois, sum_trace_mul_eq_trace_mul_map, Algebra.trace_trace] at k
  have hxBound3 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := exists_uniform_integral_power_mul fun m => (interleave2.1 L N (g.val l m) hPos13).1 fun O o => (hO O o l m).1
    have a := isIntegral_map_ringHom (algebraMap K L) (total_degree_aeval_le_sq K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [sum_single_mul_eq (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (isIntegral_map_ringHom _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (sum_single_mul_eq (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (interleave2.1 L N _ hPos13).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := exists_gl_scaling_right_product (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos hPos13).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 prodB.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(total_degree_aeval_le_sq L _ fun z hz => ?_).2 N is_galois_of_algebraic_alg_closed fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => isIntegral_map_ringHom (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (isIntegral_intCast2 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (hxBound3 O o l j)
  · exact ((k z i j).2 _ fun e m => norm_embedding_sum_galois_mul_le hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end SmoothHypersurfaces2
