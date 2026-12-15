/- Reading edition
Associates rational finite places with primes, proves primitive integer tuples have finite
norm one, and controls the places supporting their nonzero entries.
-/

module
public import P.Roth.U.UnitEquationAndIntegerRadicalReductions
public import P.Roth.R.RationalHeightAndOrthogonalityExamples
public import P.Vojta.R.RationalFinitePlacesAndPadicNorms

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

private lemma exists_prime_for_finite_place (v : FinitePlace ℚ) :
    ∃ p : ℕ, p.Prime ∧ ∀ k : ℤ, v (k : ℚ) = 1 ↔ ¬ (p : ℤ) ∣ k := by
  obtain ⟨e, he⟩ := ArithmeticCore.V.AbcCriteria.Assumptions2.rational_finite_place_prime_equivalence
  refine ⟨e v, (e v).2, fun k => ?_⟩
  have := Fact.mk (e v).2
  rw [(he v).2]
  simp only [ArithmeticCore.V.AbcCriteria.placeNorm, Option.elim_some]
  rw [← Rat.cast_one (α := ℝ), Rat.cast_inj, padicNorm.int_eq_one_iff]

private lemma finite_norm_eq_one_of_gcd_one {n : ℕ} (v : FinitePlace ℚ) (a : Fin (n + 1) → ℤ)
    (hg : Finset.univ.gcd a = 1) : finiteNorm2 v (fun i => (a i : ℚ)) = 1 := by
  obtain ⟨p, hp, hWitness⟩ := exists_prime_for_finite_place v
  obtain ⟨i₀, hi₀⟩ : ∃ i, v (a i : ℚ) = 1 := by
    by_contra h
    simp only [not_exists] at h
    have hdvd : (p : ℤ) ∣ Finset.univ.gcd a :=
      Finset.dvd_gcd fun i _ => not_not.1 fun hn => h i ((hWitness _).2 hn)
    rw [hg] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    exact hp.not_dvd_one h1
  apply le_antisymm
  · exact ciSup_le fun i => rat_finite_place_intCast_le_one v (a i)
  · have h := le_ciSup (Set.finite_range fun i => v (a i : ℚ)).bddAbove i₀
    rw [hi₀] at h
    exact h

private lemma exists_places_of_prime_support (m : ℕ) (hm0 : m ≠ 0) :
    ∃ T : Finset (FinitePlace ℚ), placesNormProduct T = (primeRadical m : ℝ) ∧
      ∀ v : FinitePlace ℚ, v ∉ T → ∀ k : ℤ,
        (∀ p : ℕ, p.Prime → p ∣ k.natAbs → p ∣ m) → v (k : ℚ) = 1 := by
  obtain ⟨e, he⟩ := ArithmeticCore.V.AbcCriteria.Assumptions2.rational_finite_place_prime_equivalence
  let f : {p // p ∈ m.primeFactors} ↪ FinitePlace ℚ :=
    ⟨fun p => e.symm ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩,
      fun p q h => Subtype.ext (congrArg (fun r : Nat.Primes => (r : ℕ)) (e.symm.injective h))⟩
  refine ⟨m.primeFactors.attach.map f, ?_, ?_⟩
  · unfold placesNormProduct primeRadical
    rw [Finset.prod_map, Nat.cast_prod, ← Finset.prod_attach m.primeFactors]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [(he _).1]
    exact congrArg (fun r : Nat.Primes => ((r : ℕ) : ℝ)) (e.apply_symm_apply _)
  · intro v hWitness k hkCond
    have hp : (e v : ℕ).Prime := (e v).2
    have := Fact.mk hp
    rw [(he v).2]
    simp only [ArithmeticCore.V.AbcCriteria.placeNorm, Option.elim_some]
    have hnd : ¬ ((e v : ℕ) : ℤ) ∣ k := by
      intro h
      apply hWitness
      have hn : (e v : ℕ) ∣ m := hkCond _ hp (Int.natCast_dvd.1 h)
      exact Finset.mem_map.2 ⟨⟨e v, Nat.mem_primeFactors.2 ⟨hp, hn, hm0⟩⟩,
        Finset.mem_attach _ _, e.symm_apply_eq.2 rfl⟩
    rw [(padicNorm.int_eq_one_iff k).2 hnd]
    simp

private lemma log_abs_norm_nonneg (v : FinitePlace ℚ) :
    0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)

theorem dependent_int_input : PrimitiveIntegerHeightRadicalBounds := by
  intro n a hg ha0
  have hm0 : (∏ j, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => Int.natAbs_ne_zero.2 (ha0 j)
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · have hw : ∀ w : InfinitePlace ℚ, infiniteNorm2 w (fun i => (a i : ℚ)) ^ w.mult = intSupNorm a := fun w => by
      rw [rat_infinite_place_mult, pow_one, rat_infinite_norm_intCast]
    unfold absoluteLogProjectiveHeight relativeMultiplicativeHeight
    rw [finprod_congr fun v => finite_norm_eq_one_of_gcd_one v a hg, finprod_one, mul_one,
      Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
      card_rat_infinite_places, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  · obtain ⟨T, hT, hout⟩ := exists_places_of_prime_support _ hm0
    have hValOne : ∀ v : FinitePlace ℚ, v ∉ T → ∀ j, v (a j : ℚ) = 1 := fun v hWitness j =>
      hout v hWitness (a j) fun p _ h =>
        h.trans (Finset.dvd_prod_of_mem (fun j => (a j).natAbs) (Finset.mem_univ j))
    have hsupp : Function.support (fun v : FinitePlace ℚ =>
        if ∃ i j, v (a i : ℚ) ≠ v (a j : ℚ) then
          Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) ⊆ ↑T := by
      intro v hWitness
      by_contra hVZero
      apply hWitness
      refine ite_eq_right_iff.2 fun h => absurd h ?_
      simp only [not_exists, not_not]
      intro i j
      rw [hValOne v hVZero i, hValOne v hVZero j]
    unfold logRadical2
    rw [Module.finrank_self, Nat.cast_one, div_one, finsum_eq_sum_of_support_subset _ hsupp]
    calc _ ≤ ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ => by
            split_ifs
            exacts [le_rfl, log_abs_norm_nonneg v]
      _ = Real.log (placesNormProduct T) := by
          unfold placesNormProduct
          rw [Real.log_prod]
          intro v _
          exact_mod_cast (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)).ne'
      _ = Real.log (primeRadical (∏ j, (a j).natAbs)) := by rw [hT]
  · have h : 0 < primeRadical (∏ j, (a j).natAbs) :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    exact_mod_cast h
  · exact le_ciSup (Finite.bddAbove_range fun i => |(a i : ℝ)|) i

end ArithmeticCore.Roth2.Subspace2
