/- Reading edition
Converts a natural-number abc inequality into a rational height bound by constructing
coprime positive summands and comparing natural and logarithmic radicals.
-/

module
public import P.Consequences.F.FinitePlaceSupportsAndRootHeights

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

private lemma valuation_int_cast_le_one (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) : v.valuation ℚ (m : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_le_one _

private lemma valuation_int_lt_one_iff_mem (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℤ) :
    v.valuation ℚ (m : ℚ) < 1 ↔ (m : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) m]
  exact v.valuation_lt_one_iff_mem _

private lemma exists_place_over_prime_norm_eq {p : ℕ} (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 ℚ), (p : 𝓞 ℚ) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal = p := by
  have hI : Ideal.absNorm (Ideal.span {(p : 𝓞 ℚ)}) = p := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  have hNonzero : Ideal.span {(p : 𝓞 ℚ)} ≠ ⊤ := fun h => hp.one_lt.ne' (by rw [← hI, h, Ideal.absNorm_top])
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  have hdvd : Ideal.absNorm M ∣ p := hI ▸ Ideal.absNorm_dvd_absNorm_of_le hle
  have hM1 : Ideal.absNorm M ≠ 1 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have hMp : Ideal.absNorm M = p := ((Nat.dvd_prime hp).1 hdvd).resolve_left hM1
  have hMBound : M ≠ ⊥ := fun h => hp.ne_zero (by rw [← hMp, h, Ideal.absNorm_bot])
  exact ⟨⟨M, hM.isPrime, hMBound⟩, hle (Ideal.mem_span_singleton_self _), hMp⟩

private lemma log_natural_radical_le_logarithmic_radical {y : ℚ} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    log (abcRadical (y.num * y.den * (y.num - y.den)).natAbs) ≤ logarithmicRadical2 y := by
  classical
  set m := (y.num * (y.den : ℤ) * (y.num - y.den)).natAbs with hm
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | v.valuation ℚ y ≠ 1 ∨ v.valuation ℚ (y - 1) ≠ 1} with hS
  have hfin : S.Finite := by
    refine (((finite_valuation_lt_one hy0).union (finite_valuation_gt_one y)).union
      ((finite_valuation_lt_one (sub_ne_zero.2 hy1)).union
        (finite_valuation_gt_one (y - 1)))).subset fun v hWitness => ?_
    rcases hWitness with h | h
    · exact Or.inl (lt_or_gt_of_ne h)
    · exact Or.inr (lt_or_gt_of_ne h)
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hmem : ∀ p ∈ m.primeFactors, ∃ v ∈ hfin.toFinset, Ideal.absNorm v.asIdeal = p := by
    intro p hp
    obtain ⟨v, hvAux6, hvp⟩ := exists_place_over_prime_norm_eq (Nat.prime_of_mem_primeFactors hp)
    refine ⟨v, hfin.mem_toFinset.2 ?_, hvp⟩
    by_contra hWitness
    simp only [hS, Set.mem_ofPred_eq, not_or, not_not] at hWitness
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp)
    have hMapEq : ((y.num * y.den * (y.num - y.den) : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [hc, Int.cast_mul, Int.cast_natCast]
      exact v.asIdeal.mul_mem_right _ hvAux6
    have h1 := (valuation_int_lt_one_iff_mem v _).2 hMapEq
    have hnum : (y.num : ℚ) = y * ((y.den : ℤ) : ℚ) := by rw [Int.cast_natCast, Rat.mul_den_eq_num]
    have e : ((y.num * y.den * (y.num - y.den) : ℤ) : ℚ) = y * (y - 1) * ((y.den : ℤ) : ℚ) ^ 3 := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, hnum]
      ring
    rw [e, map_mul, map_mul, map_pow, hWitness.1, hWitness.2, one_mul, one_mul] at h1
    have hden : v.valuation ℚ ((y.den : ℤ) : ℚ) < 1 := by
      by_contra h
      have h' := le_antisymm (valuation_int_cast_le_one v _) (not_lt.1 h)
      rw [h', one_pow] at h1
      exact lt_irrefl _ h1
    have hNum2 : v.valuation ℚ (y.num : ℚ) < 1 := by
      rw [hnum, map_mul, hWitness.1, one_mul]
      exact hden
    obtain ⟨u, w, huw⟩ := hcop
    have hOneMem4 : ((u * y.num + w * y.den : ℤ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul]
      exact add_mem (v.asIdeal.mul_mem_left _ ((valuation_int_lt_one_iff_mem v _).1 hNum2))
        (v.asIdeal.mul_mem_left _ ((valuation_int_lt_one_iff_mem v _).1 hden))
    rw [huw, Int.cast_one] at hOneMem4
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 hOneMem4)
  have hsum : logarithmicRadical2 y = ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [logarithmicRadical2, Module.finrank_self, Nat.cast_one, div_one]
    change (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) = _
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  have hMemRadical : log (abcRadical m : ℝ) = ∑ p ∈ m.primeFactors, log (p : ℝ) := by
    rw [abcRadical, Nat.cast_prod, Real.log_prod fun p hp => ?_]
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [hMemRadical, hsum]
  calc ∑ p ∈ m.primeFactors, log (p : ℝ)
      ≤ ∑ p ∈ hfin.toFinset.image (fun v => Ideal.absNorm v.asIdeal), log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => log_natCast_nonneg p
        obtain ⟨v, hWitness, rfl⟩ := hmem p hp
        exact Finset.mem_image_of_mem _ hWitness
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) :=
        Finset.sum_image_le_of_nonneg fun p _ => log_natCast_nonneg p

private lemma exists_coprime_sum_of_int_pair {a b : ℤ} (hb : 0 < b) (hab : IsCoprime a b) (ha : a ≠ 0) (hNonzero : a ≠ b) :
    ∃ x z : ℕ, 0 < x ∧ 0 < z ∧ x.Coprime z ∧ max a.natAbs b.natAbs ≤ x + z ∧
      x * z * (x + z) = (a * b * (a - b)).natAbs := by
  obtain ⟨u, w, huw⟩ := hab
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = -(x : ℤ) := ⟨a.natAbs, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = z := ⟨b.natAbs, by omega⟩
    refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨-u, w, by linear_combination huw⟩, by omega, ?_⟩
    rw [show -(x : ℤ) * z * (-(x : ℤ) - z) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
  · exact absurd h ha
  · rcases lt_or_gt_of_ne hNonzero with h' | h'
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, a = x := ⟨a.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, b = x + z := ⟨(b - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, w, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show (x : ℤ) * (x + z) * (x - (x + z)) = -((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_neg, Int.natAbs_natCast]
    · obtain ⟨x, rfl⟩ : ∃ x : ℕ, b = x := ⟨b.natAbs, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, a = x + z := ⟨(a - x).natAbs, by omega⟩
      refine ⟨x, z, by omega, by omega, Nat.isCoprime_iff_coprime.1 ⟨u + w, u, by linear_combination huw⟩,
        by omega, ?_⟩
      rw [show ((x : ℤ) + z) * x * (x + z - x) = ((x * z * (x + z) : ℕ) : ℤ) by push_cast; ring,
        Int.natAbs_natCast]

theorem abc_height_rat_of_natural_inequality {δ : ℝ} {K : ℕ} (hδ : 0 ≤ δ) (hK : AbcInequalityAt δ K) :
    AbcHeightAt ℚ δ (log ((K : ℝ) + 1)) := by
  intro y hy0 hy1
  have hcop : IsCoprime y.num (y.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 y.reduced
  have hNonzero : y.num ≠ y.den := fun h => hy1 (by
    rw [← Rat.num_div_den y, h, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 y.den_nz)])
  obtain ⟨x, z, hx, hz, hxz, hmax, hProdBound⟩ :=
    exists_coprime_sum_of_int_pair (Int.natCast_pos.2 y.den_pos) hcop (Rat.num_ne_zero.2 hy0) hNonzero
  have hw := hK x z (x + z) hx hz hxz rfl
  rw [hProdBound] at hw
  have hMemRadical := log_natural_radical_le_logarithmic_radical hy0 hy1
  set R : ℕ := abcRadical (y.num * y.den * (y.num - y.den)).natAbs with hR
  have hRBound : (0 : ℝ) < R := by
    rw [hR, abcRadical, Nat.cast_prod]
    exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hHeight : ht y ≤ log ((x + z : ℕ) : ℝ) := by
    rw [ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
    refine Real.log_le_log (Nat.cast_pos.2 (lt_of_lt_of_le y.den_pos (le_max_right _ _))) ?_
    rw [Int.natAbs_natCast] at hmax
    exact_mod_cast hmax
  have h1 : log ((x + z : ℕ) : ℝ) ≤ log (((K : ℝ) + 1) * (R : ℝ) ^ (1 + δ)) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x + z))
      (hw.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  rw [Real.log_mul hK1.ne' (by positivity), Real.log_rpow hRBound] at h1
  have hl : 0 ≤ log ((K : ℝ) + 1) := Real.log_nonneg (by linarith [K.cast_nonneg (α := ℝ)])
  nlinarith [mul_le_mul_of_nonneg_left hMemRadical (by linarith : (0 : ℝ) ≤ 1 + δ), mul_nonneg hδ hl]

end ArithmeticResults
