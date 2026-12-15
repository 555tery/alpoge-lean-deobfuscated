/- Reading edition
Proves that if the regular functions have rank at most r+1 over a domain then the form
datum satisfies the orthonormal column condition at level r.
-/

module

public import P.AbelianHeights.D.DeterminantMinorAndFrameStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem rank_bound_minors_vanish : rankBoundImpliesMinorsVanish := by
  intro g n n' r ι B S R K J L _ _ _ _ _ _ _ 𝒟 μ hrank z γ
  have one_mem : (1 : K) ∈ 𝒟.poleBoundedSubmodule2 n := fun c => by
    simpa using pow_mem (𝒟.hPoleMem c) n
  have hNotIndep : ¬LinearIndependent R (fun k => Option.elim k ⟨1, one_mem⟩ z) := fun h => by
    have := h.cardinal_le_rank.trans hrank
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hNotIndep
  have hOneZero : 𝒟.derivVector ⟨1, one_mem⟩ = 0 := by
    ext a
    simp [DifferentialReductionData.derivVector]
  have hsum : ∑ j, c (some j) • 𝒟.derivVector (z j) = 0 := by
    have := congrArg 𝒟.derivVector hc
    simp only [Fintype.sum_option, Option.elim, map_add, map_smul, map_sum, hOneZero, smul_zero,
      zero_add, map_zero] at this
    exact this
  have hCoeffNeZero : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have hCoeffZero : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply 𝒟.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, hCoeffZero, Algebra.smul_def] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (hCoeffZero j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hCoeffNeZero, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm, map_sum] using congrArg (μ.form (γ i)) hsum

end ArithmeticCore.AbelianHeights2.SlotRelation
