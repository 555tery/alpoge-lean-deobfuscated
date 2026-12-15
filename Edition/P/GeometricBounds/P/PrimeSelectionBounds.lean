/- Reading edition
Shows algebraic integers have absolute value at most one at finite places and bounds prime
sums over places dividing an integer by degree times its logarithm, proving prime
selection.
-/

import P.GeometricBounds.S.StageFamilyBasicFacts

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

namespace PrimeSelectionBound2

variable {F : Type} [Field F] [NumberField F]

theorem finitePlace_le_one (w : FinitePlace F) (x : 𝓞 F) : w (algebraMap (𝓞 F) F x) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (R := 𝓞 F) (K := F) (v := w.maximalIdeal) x

theorem prime_sum_le_log_nat (m : ℕ) (hm : 0 < m) (hS : {w : FinitePlace F | w m ≠ 1}.Finite) :
    primeSum2 {w : FinitePlace F | w m ≠ 1} ≤ finrank ℚ F * Real.log m := by
  have hdvd : ∏ w ∈ hS.toFinset, w.maximalIdeal.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ h => ?_) fun w hw => ?_
    · exact IsDedekindDomain.HeightOneSpectrum.isCoprime_of_ne _ _ (FinitePlace.maximalIdeal_injective.ne h)
    · rw [Ideal.dvd_span_singleton]
      by_contra h
      have h1 := (FinitePlace.norm_eq_one_iff_notMem (R := 𝓞 F) (K := F) (v := w.maximalIdeal) _).mpr h
      rw [FinitePlace.norm_embedding_eq, map_natCast] at h1
      exact (hS.mem_toFinset.mp hw) h1
  have hnorm := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hnorm
  have hle := Nat.le_of_dvd (pow_pos hm _) hnorm
  have hNonzero : ∀ w : FinitePlace F, (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun w => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
  rw [primeSum2, finsum_mem_eq_finite_toFinset_sum _ hS, ← Real.log_prod fun w _ => hNonzero w, ← Real.log_pow]
  refine Real.log_le_log (Finset.prod_pos fun w _ => (Nat.cast_nonneg _).lt_of_ne' (hNonzero w)) ?_
  exact_mod_cast hle

end PrimeSelectionBound2

theorem prime_selection : BadPrimeStep := by
  intro additionLawsExistIff discr n F _ _ u m hn hm hu h
  obtain ⟨u, rfl⟩ : ∃ x : 𝓞 F, algebraMap (𝓞 F) F x = u := ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨hmonic, -, hDiscr, -⟩ := discr n F (algebraMap (𝓞 F) F u) hn
  have hS : {w : FinitePlace F | w m ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) (Nat.cast_ne_zero.mpr hm.ne')
  have hsub : {w | ¬ HasGoodReductionAt4 (stageSlot n (algebraMap (𝓞 F) F u)) w} ⊆ {w : FinitePlace F | w m ≠ 1} := by
    intro w hw h1
    refine hw ⟨1, 0, 1, stageSlot n (algebraMap (𝓞 F) F u), one_ne_zero, by simp, hmonic, fun i => ?_, ?_⟩
    · rw [← map_stage_slot, coeff_map]
      exact PrimeSelectionBound2.finitePlace_le_one w _
    · have h2 := h w h1
      rw [map_mul] at h2
      have hn1 : w n ≤ 1 := by simpa using PrimeSelectionBound2.finitePlace_le_one w n
      have hBasicBound : w (algebraMap (𝓞 F) F u ^ (n + 1) - (n + 1) ^ (n + 1)) ≤ 1 := by
        simpa using PrimeSelectionBound2.finitePlace_le_one w (u ^ (n + 1) - (n + 1) ^ (n + 1))
      have hn2 : w n = 1 := hn1.antisymm (by nlinarith [apply_nonneg w (n : F)])
      rw [hn2, one_mul] at h2
      have h3 := congrArg w hDiscr
      rw [map_pow, map_pow, map_mul, map_pow, hn2, h2, one_pow, one_mul, one_pow] at h3
      exact (pow_eq_one_iff_of_nonneg (apply_nonneg w _) two_ne_zero).mp h3
  exact ⟨hS.subset hsub, ((additionLawsExistIff.1 F _ _).2 hS hsub).trans (PrimeSelectionBound2.prime_sum_le_log_nat m hm hS)⟩

end ArithmeticCore.MilnorWood2.AbcCriteria
