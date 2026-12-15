/- Reading edition
Proves finite-place facts about integers and primes, then combines a ramification
closeness lemma with a discriminant prime bound to bound log|disc K| when distinct
embeddings lack spread.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.R.RamifiedPrimesAndCongruentEmbeddings
import P.AdditionalResults.D.DiscriminantPrimeFactorBound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation
open NumberField Module

namespace P

theorem discriminant_log_bound_holds : TwoEmbeddingInterpolation.Resultant3.log_discr_le_sq_mul_sum_log_primes := fun K _ _ => log_discr_le_sq_mul_sum_log_primes K

theorem finitePlace_natCast_le_one5 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using TwoEmbeddingInterpolation.P.place_integer_le_one w (n : 𝓞 L)

theorem finitePlace_intCast_le_one3 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using TwoEmbeddingInterpolation.P.place_integer_le_one w (n : 𝓞 L)

theorem eq_of_both_primes_small_at_place {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra hNonzero
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hNonzero
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := finitePlace_intCast_le_one3 w (Nat.gcdA p q)
  have hb := finitePlace_intCast_le_one3 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem exists_places_above_prime {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (finitePlace_natCast_le_one5 w p) h⟩, fun h => h.2.ne⟩

theorem sum_neg_log_place_prime_eq {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hProdNorm := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (finitePlace_natCast_le_one5 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at hProdNorm
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at hProdNorm
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at hProdNorm
      have hNonzero : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast hNonzero
      exact this (by exact_mod_cast hProdNorm.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), hProdNorm]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem sum_log_primes_le (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem discriminant_bound_of_spread (h5 : TwoEmbeddingInterpolation.Resultant3.exists_distinct_congruent_embeddings) (h7 : TwoEmbeddingInterpolation.Resultant3.log_discr_le_sq_mul_sum_log_primes) : TwoEmbeddingInterpolation.Resultant3.hRateLe := by
  intro K _ _ p₀ θ hθ hThetaBound
  classical
  have hY : ∀ q : (K →+* AlgNumbers) × (K →+* AlgNumbers), ∃ Y : Finset AlgNumbers, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgNumbers) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : CongruencePlaces s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (hThetaBound q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose finSets hFinitePlus using hY
  let b := Module.finBasis ℚ K
  let T : Finset AlgNumbers := Finset.univ.biUnion finSets ∪
    Finset.univ.biUnion (fun σ : K →+* AlgNumbers => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ AlgNumbers := IntermediateField.adjoin ℚ (T : Set AlgNumbers)
  haveI : Algebra.IsAlgebraic ℚ AlgNumbers := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have hSubsetF : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have hEmbedMem : ∀ (σ : K →+* AlgNumbers) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (hSubsetF _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* AlgNumbers := algebraMap F AlgNumbers
  let restrictEmbed : (K →+* AlgNumbers) → (K →+* F) := fun σ => σ.codRestrict F (hEmbedMem σ)
  have hj : ∀ σ, j.comp (restrictEmbed σ) = σ := fun σ => RingHom.ext fun x => rfl
  have hCompInj : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* AlgNumbers, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨restrictEmbed σ, hj σ⟩
  have hwt : ∀ q : (K →+* AlgNumbers) × (K →+* AlgNumbers), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : CongruencePlaces s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra hControl4
    push Not at hControl4
    exact hFinitePlus q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, hSubsetF y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, hControl4⟩
  set d := finrank ℚ K with hd
  let largeDiscrPrimes : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ largeDiscrPrimes, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hDvdDiscr : ∀ p ∈ largeDiscrPrimes, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have hPrimeGt : ∀ p ∈ largeDiscrPrimes, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => exists_places_above_prime p
  choose placesOf hWp using hWp
  let W : Finset (FinitePlace F) := largeDiscrPrimes.biUnion placesOf
  have hPlaceSmall : ∀ w ∈ W, ∃ p ∈ largeDiscrPrimes, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ largeDiscrPrimes, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ largeDiscrPrimes, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ largeDiscrPrimes, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact eq_of_both_primes_small_at_place w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* AlgNumbers) := inferInstance
  have hChooseEmb : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ largeDiscrPrimes, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ largeDiscrPrimes, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', hNonzero, hValEq42⟩ := h5 K F j hsurj w p (hDvdDiscr p hp) hw
      exact ⟨(s, s'), fun _ => ⟨hNonzero, hValEq42⟩⟩
    · exact ⟨(restrictEmbed σ₀, restrictEmbed σ₀), fun h' => absurd h' h⟩
  choose hGrowth48 hqf using hChooseEmb
  let placeEmbPair : FinitePlace F → (K →+* AlgNumbers) × (K →+* AlgNumbers) := fun w => (j.comp (hGrowth48 w).1, j.comp (hGrowth48 w).2)
  let distinctPairs : Finset ((K →+* AlgNumbers) × (K →+* AlgNumbers)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, placeEmbPair w ∈ distinctPairs := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (hPlaceSmall w hw)).1 (hCompInj _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have hPairSum : ∀ q ∈ distinctPairs, ∑ w ∈ W with placeEmbPair w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => placeEmbPair w = q), ∃ p ∈ largeDiscrPrimes, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := hPlaceSmall w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have hPlaceEq : ∀ w ∈ W.filter (fun w => placeEmbPair w = q), hGrowth48 w = (restrictEmbed q.1, restrictEmbed q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (hGrowth48 w).1 = j.comp (restrictEmbed q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (hGrowth48 w).2 = j.comp (restrictEmbed q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (hCompInj _ _ h1) (hCompInj _ _ h2)
      let Λ : CongruencePlaces (restrictEmbed q.1) (restrictEmbed q.2) p₀ :=
        { S := W.filter (fun w => placeEmbPair w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          hundred_le_lam := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPrimeGt p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have hValEq42 := (hqf w (hPlaceSmall w (Finset.mem_filter.mp hw).1)).2
            rw [hPlaceEq w hw] at hValEq42
            exact hValEq42 a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ distinctPairs, ∑ w ∈ W with placeEmbPair w = q, l w
        ≤ ∑ q ∈ distinctPairs, θ * finrank ℚ F := Finset.sum_le_sum hPairSum
      _ = distinctPairs.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : distinctPairs.card ≤ d ^ 2 := by
            calc distinctPairs.card ≤ (Finset.univ : Finset ((K →+* AlgNumbers) × (K →+* AlgNumbers))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K AlgNumbers, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ largeDiscrPrimes, Real.log (p : ℝ) := by
    have hdisj : (largeDiscrPrimes : Set ℕ).PairwiseDisjoint placesOf := by
      intro p hp p' hp' hNonzero
      show Disjoint (placesOf p) (placesOf p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => hNonzero ?_
      exact eq_of_both_primes_small_at_place w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ placesOf p, l w = ∑ w ∈ placesOf p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact sum_neg_log_place_prime_eq p (hPprime p hp) (placesOf p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have hFinrankPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLogPrimeSum : ∑ p ∈ largeDiscrPrimes, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ largeDiscrPrimes, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' hFinrankPos
  have hSmallPrimeSum : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    sum_log_primes_le p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have hDiscrBound := h7 K
  have hDSqNonneg : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := hDiscrBound
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ hDSqNonneg
        rw [← hsplit]
        exact add_le_add hLogPrimeSum hSmallPrimeSum

theorem ramified_prime_close_embeddings : TwoEmbeddingInterpolation.Resultant3.exists_distinct_congruent_embeddings := by
  intro K L _ _ _ _ j hj w p hPrime hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K AlgNumbers]
  exact _root_.TwoEmbeddingInterpolation.exists_distinct_congruent_embeddings hL p hPrime w hw

theorem discriminant_bound_spread_holds : TwoEmbeddingInterpolation.Resultant3.hRateLe := discriminant_bound_of_spread ramified_prime_close_embeddings discriminant_log_bound_holds

end P

end TwoEmbeddingInterpolation
