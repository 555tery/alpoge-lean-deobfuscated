/- Reading edition
Establishes computability of a combined numerical bound and applies it at the squared
parameter to obtain a factorial bound for endomorphism idempotents.
-/

import P.Periods.R.RosatiEmbeddingIntoEuclideanSpace
import P.AdditionalResults.B.BoundedIdempotentAdjointSums
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Matrix Independence4 Computable2

private theorem computable_bound3 : Computable finalCoordinateBound := by
  have hρ : Computable fun t : ℕ => (t + 2) ^ t := tailComplementSum.pow (tailComplementSum.add .id (.const 2)) .id
  have hd : Computable factorialPowerFactorial :=
    tailComplementSum.factorial2 (tailComplementSum.mul (tailComplementSum.factorial2 .id) (tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul .id .id) (.const 1)) .id))
  have hi : Computable shortBasisBound := tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul (tailComplementSum.mul (.const 2) .id) hρ) (.const 1)) .id
  have hc : Computable approximationBound := tailComplementSum.mul (tailComplementSum.mul (.const 2) hi) (tailComplementSum.factorial2 hi)
  exact tailComplementSum.mul (tailComplementSum.factorial2 .id)
    (tailComplementSum.pow (tailComplementSum.add (tailComplementSum.mul hc (tailComplementSum.mul .id (tailComplementSum.mul (tailComplementSum.mul hd (tailComplementSum.mul hc hρ)) hρ))) (.const 1)) .id)

theorem idempotent_bounded : IdempotentSplittingBound := by
  refine ⟨fun t => finalCoordinateBound (t * t), computable_bound3.comp (tailComplementSum.mul .id .id),
    fun κ _ _ j E t hκ hE hS e he heSpec => ?_⟩
  obtain ⟨F, adjoint, norm⟩ := hE.exists_adjoint_embedding2
  have homogeneousImage : F.GeneratedByShort (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (endomorphismRing j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨r, x, w, hx, hw⟩ := homogeneousImage.exists_adjoint_sum_of_idempotent
    (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) (e := ⟨e, he⟩) (Subtype.ext heSpec)
  have key : (w : Matrix κ κ ℤ) * E⁻¹ * ∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k =
      (finalCoordinateBound (t * t)).factorial • e := by
    rw [mul_assoc, Finset.mul_sum]
    simpa only [Subring.coe_mul, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_nsmul, adjoint, mul_assoc]
      using congrArg Subtype.val hw
  refine ⟨∑ k, (x k : Matrix κ κ ℤ)ᵀ * E * x k, ?_, ?_, ?_, fun v y hy => ⟨((w : Matrix κ κ ℤ) * E⁻¹) *ᵥ y, ?_⟩⟩
  · simp [transpose_sum, hE.alternating, mul_assoc]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, show _ * e = _ from congrArg Subtype.val (hx k)]
  · change (jᵀ * (Int.castRingHom ℝ).mapMatrix _).PosSemidef
    rw [map_sum, Finset.mul_sum]
    refine posSemidef_sum _ fun k _ => ?_
    have c : j * _ = _ * j := (x k).2 j rfl
    convert hE.positive.posSemidef.conjTranspose_mul_mul_same ((Int.castRingHom ℝ).mapMatrix (x k : Matrix κ κ ℤ))
      using 1
    rw [map_mul, map_mul, conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← transpose_mul, c, transpose_mul]
    rfl
  · have c := congrArg (fun A => (Int.castRingHom ℝ).mapMatrix A *ᵥ v) key
    simp only [map_mul _ (_ * _), map_nsmul, ← mulVec_mulVec, smul_mulVec] at c
    refine c.symm.trans (funext fun i => ?_)
    rw [show (Int.castRingHom ℝ).mapMatrix _ *ᵥ v = _ from hy]
    exact ((Int.castRingHom ℝ).map_mulVec _ y i).symm

end PeriodLatticeRealization
