/- Reading edition
Uses residue kernel and uniqueness hypotheses to bound the number of Witt homomorphisms
sending a nonzero algebraic integer to a nonunit by its norm’s p-adic valuation.
-/

import P.NumberFields.R.ResidueHomCountDividesIdealNormPart2

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

omit [NumberField 𝔽] in
private lemma reduction_eq_zero_of_nonunit (P : Nat.Primes) (τ : 𝓞 𝔽 →+* ResidueClosureWittVectors P) (a : 𝓞 𝔽)
    (h : ¬ IsUnit (τ a)) : Pair.upper_companion ⟨P, τ⟩ a = 0 := by
  by_contra h'
  exact h (WittVector.isUnit_of_coeff_zero_ne_zero (τ a) (by simpa [Pair.upper_companion] using h'))

theorem card_nonunit_homs_le_norm_valuation (prime : WittResidueKernelAndUniqueness) (P : Nat.Primes) (a : 𝓞 𝔽) (s : Finset (𝓞 𝔽 →+* ResidueClosureWittVectors P))
    (ha : a ≠ 0) (hs : ∀ τ ∈ s, ¬ IsUnit (τ a)) : s.card ≤ padicValInt P (Algebra.norm ℤ a) := by
  classical
  let ψ : (𝓞 𝔽 →+* ResidueClosureWittVectors P) → (𝓞 𝔽 →+* algClosureZMod P) := fun τ => Pair.upper_companion ⟨P, τ⟩
  have hinj : Set.InjOn ψ s := fun τ _ τ' _ h => (prime 𝔽 P).2 τ τ' fun x => by
    simpa [ψ, Pair.upper_companion] using congrArg (fun f => f x) h
  let K := s.image fun τ => RingHom.ker (ψ τ)
  have hmem : ∀ 𝔭 ∈ K, a ∈ 𝔭 ∧ Prime 𝔭 := by
    intro 𝔭 hPMem
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hPMem
    have hAMemKer : a ∈ RingHom.ker (ψ τ) := RingHom.mem_ker.2 (reduction_eq_zero_of_nonunit P τ a (hs τ hτ))
    refine ⟨hAMemKer, Ideal.prime_of_isPrime ?_ (RingHom.ker_isPrime _)⟩
    intro hbot
    rw [hbot, Ideal.mem_bot] at hAMemKer
    exact ha hAMemKer
  have hcard : s.card = ∑ 𝔭 ∈ K, (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card :=
    Finset.card_eq_sum_card_image _ s
  have hPowDvdNorm : ∀ 𝔭 ∈ K, (P : ℕ) ^ (s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).card ∣ Ideal.absNorm 𝔭 := by
    intro 𝔭 _
    have h := prime_pow_card_dvd_absNorm P 𝔭 ((s.filter fun τ => RingHom.ker (ψ τ) = 𝔭).image ψ) (by
      intro φ hφ
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hφ
      exact (Finset.mem_filter.1 hτ).2)
    rwa [Finset.card_image_of_injOn (hinj.mono fun τ hτ => (Finset.mem_filter.1 hτ).1)] at h
  have hProdDvd : ∏ 𝔭 ∈ K, 𝔭 ∣ Ideal.span {a} :=
    Finset.prod_primes_dvd _ (fun 𝔭 h => (hmem 𝔭 h).2)
      fun 𝔭 h => Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (hmem 𝔭 h).1)
  have hnorm : (P : ℕ) ^ s.card ∣ (Algebra.norm ℤ a).natAbs := by
    rw [hcard, ← Finset.prod_pow_eq_pow_sum, ← Ideal.absNorm_span_singleton]
    refine (Finset.prod_dvd_prod_of_dvd _ _ hPowDvdNorm).trans ?_
    rw [← map_prod]
    exact map_dvd Ideal.absNorm hProdDvd
  have hNormANeZero : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  exact ((padicValInt_dvd_iff s.card _).1 (Int.natCast_dvd.2 (by simpa using hnorm))).resolve_left hNormANeZero

end ArithmeticCore.NumberFields
