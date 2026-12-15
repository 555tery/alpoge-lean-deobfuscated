/- Reading edition
Establishes prime-by-prime exponent inequalities linking discriminant, coefficients and
gcd data of primitive curves, including that a prime at least five dividing the
discriminant and one coefficient divides both.
-/

module
public import P.Consequences.C.ConductorCountingArithmeticReductions

public section

namespace ArithmeticResults.DiscriminantCounting

open StatementData

private theorem factorization_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply',
    Finset.sum_congr rfl fun p hp => by rw [(hS p hp).factorization, Finsupp.single_apply]]
  simp

private theorem dvd_B_of_dvd_disc_A {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ discriminantForm A B) (hA : (p : ℤ) ∣ A) : (p : ℤ) ∣ B := by
  have hZAux := Nat.prime_iff_prime_int.mp hp
  have hPow27 : (p : ℤ) ∣ 27 * B ^ 2 :=
    (dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)).mp hD
  rcases hZAux.dvd_or_dvd hPow27 with h | h
  · have h3 : p ∣ 3 ^ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
    omega
  · exact hZAux.dvd_of_dvd_pow h

private theorem dvd_A_of_dvd_disc_B {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {A B : ℤ}
    (hD : (p : ℤ) ∣ discriminantForm A B) (hB : (p : ℤ) ∣ B) : (p : ℤ) ∣ A := by
  have hZAux := Nat.prime_iff_prime_int.mp hp
  have h4 : (p : ℤ) ∣ 4 * A ^ 3 :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hB two_ne_zero) 27)).mp hD
  rcases hZAux.dvd_or_dvd h4 with h | h
  · have h2 : p ∣ 2 ^ 2 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · exact hZAux.dvd_of_dvd_pow h

private theorem factorization_pow_mul_pow {q : ℕ} (hq : q.Prime) (k c : ℕ) {m : ℕ}
    (hm : m ≠ 0) (p : ℕ) :
    (q ^ k * m ^ c).factorization p = (if q = p then k else 0) + c * m.factorization p := by
  rw [Nat.factorization_mul (pow_ne_zero k hq.ne_zero) (pow_ne_zero c hm), Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

private theorem local_exponent_inequality {p r s k n α β δ u v w G : ℕ} (hp : p = 2 ∨ p = 3 ∨ 5 ≤ p)
    (hr : r ≤ 1 ∧ (1 ≤ r → 1 ≤ u + v + w))
    (hs : s ≤ 1 ∧ (1 ≤ s → 5 ≤ p ∧ 1 ≤ α ∧ 1 ≤ β ∧ u + v + w = 0))
    (hu : u + G = (if 2 = p then 2 else 0) + 3 * α)
    (hWitness : v + G = (if 3 = p then 3 else 0) + 2 * β) (hw : w + G = δ)
    (hG : G = min ((if 2 = p then 2 else 0) + 3 * α) ((if 3 = p then 3 else 0) + 2 * β))
    (hReductionBound : ¬ (4 ≤ α ∧ 6 ≤ β)) (hkBound6 : p = 2 → 12 ≤ k) (hKCube : p = 3 → 14 ≤ k)
    (hn1 : 5 ≤ p → 1 ≤ δ → 1 ≤ n) (hn2 : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 2 ≤ n)
    (hab : 5 ≤ p → 1 ≤ δ → 1 ≤ α → 1 ≤ β) (hba : 5 ≤ p → 1 ≤ δ → 1 ≤ β → 1 ≤ α) :
    r + G + s ≤ k + n + α + β := by
  rcases hp with rfl | rfl | h5
  · norm_num at hu hWitness hG
    have := hkBound6 rfl
    clear hKCube hn1 hn2 hab hba hw
    omega
  · norm_num at hu hWitness hG
    have := hKCube rfl
    clear hkBound6 hn1 hn2 hab hba hw
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hG
    rw [ite_eq_right (by omega)] at hu
    rw [ite_eq_right (by omega)] at hWitness
    clear hkBound6 hKCube
    rcases Nat.eq_zero_or_pos δ with hδ | hδ
    · clear hn1 hn2 hab hba
      omega
    · have := hn1 h5 hδ
      replace hn2 := hn2 h5 hδ
      replace hab := hab h5 hδ
      replace hba := hba h5 hδ
      omega

theorem radical_valuation_bound : IntegralRadicalFromPairIdentities := by
  intro hBCEqA A B hReductionBound hA hB hD
  obtain ⟨-, -, -, -, hPullbackData⟩ := hBCEqA A B hA hB hD
  have ha : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hb : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hd : (discriminantForm A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have hAuxBound3 : 2 ^ 2 * A.natAbs ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ha)
  have hTwoLe : 3 ^ 3 * B.natAbs ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)
  have hg : discriminantTermGcd A B ≠ 0 := Nat.gcd_ne_zero_left (by norm_num at hAuxBound3 ⊢; exact hAuxBound3)
  have hgA : (discriminantTermGcd A B : ℤ) ∣ 4 * A ^ 3 := by
    rw [Int.natCast_dvd]
    simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _
  have hgB : (discriminantTermGcd A B : ℤ) ∣ 27 * B ^ 2 := by
    rw [Int.natCast_dvd]
    simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _
  have hU : (reducedCubicTerm A B).natAbs * discriminantTermGcd A B = 2 ^ 2 * A.natAbs ^ 3 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgA)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hV : (reducedSquareTerm A B).natAbs * discriminantTermGcd A B = 3 ^ 3 * B.natAbs ^ 2 := by
    have h := congrArg Int.natAbs (Int.ediv_mul_cancel hgB)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow] at h
    exact h
  have hW : (reducedDiscriminant A B).natAbs * discriminantTermGcd A B = (discriminantForm A B).natAbs := by
    have h : reducedDiscriminant A B * discriminantTermGcd A B = discriminantForm A B := by
      rw [reducedDiscriminant, add_mul, reducedCubicTerm, reducedSquareTerm, Int.ediv_mul_cancel hgA,
        Int.ediv_mul_cancel hgB, discriminantForm]
    rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
  have habc : (normalizedAbcPair A B).1 * (normalizedAbcPair A B).2 * ((normalizedAbcPair A B).1 + (normalizedAbcPair A B).2) =
      (reducedCubicTerm A B).natAbs * (reducedSquareTerm A B).natAbs * (reducedDiscriminant A B).natAbs := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hg) 3) ?_
    rw [hPullbackData, ← hW]
    norm_num at hU hV
    rw [← hU, ← hV]
    ring
  rw [habc]
  set U := (reducedCubicTerm A B).natAbs
  set V := (reducedSquareTerm A B).natAbs
  set W := (reducedDiscriminant A B).natAbs
  set g := discriminantTermGcd A B
  have hU3 : U ≠ 0 := left_ne_zero_of_mul (hU ▸ hAuxBound3)
  have hV0 : V ≠ 0 := left_ne_zero_of_mul (hV ▸ hTwoLe)
  have hWNeZero : W ≠ 0 := left_ne_zero_of_mul (hW ▸ hd)
  have hProdNe5 : U * V * W ≠ 0 := mul_ne_zero (mul_ne_zero hU3 hV0) hWNeZero
  have hr : abcRadical (U * V * W) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hs : omittedCommonPrimeProduct A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  have hN : conductorAwayFromTwoThree A B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => by
    have hqPos2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    split_ifs
    exacts [pow_ne_zero 2 hqPos2, hqPos2]
  have hK : twoThreePowerFactor ≠ 0 := by norm_num [twoThreePowerFactor]
  refine Nat.le_of_dvd (Nat.pos_of_ne_zero (by positivity)) ((Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hr hg) hs) (by positivity)).mp (Finsupp.le_def.mpr fun p => ?_))
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul (mul_ne_zero hr hg) hs, Nat.factorization_mul hr hg,
    Nat.factorization_mul (by positivity) hb, Nat.factorization_mul (by positivity) ha,
    Nat.factorization_mul hK hN]
  simp only [Finsupp.add_apply]
  have hFactEq2 : (U * V * W).factorization p =
      U.factorization p + V.factorization p + W.factorization p := by
    rw [Nat.factorization_mul (mul_ne_zero hU3 hV0) hWNeZero, Nat.factorization_mul hU3 hV0]
    rfl
  have hDvdIff : p ∣ U * V * W ↔
      1 ≤ U.factorization p + V.factorization p + W.factorization p := by
    rw [hp.dvd_iff_one_le_factorization hProdNe5, hFactEq2]
  have hDvdFact : ∀ {z : ℤ}, z ≠ 0 → ((p : ℤ) ∣ z ↔ 1 ≤ z.natAbs.factorization p) := fun hz => by
    rw [Int.natCast_dvd, hp.dvd_iff_one_le_factorization (Int.natAbs_ne_zero.mpr hz)]
  have hMemRadical : (abcRadical (U * V * W)).factorization p ≤ 1 ∧ (1 ≤ (abcRadical (U * V * W)).factorization p →
      1 ≤ U.factorization p + V.factorization p + W.factorization p) := by
    rw [abcRadical, factorization_prod_primes fun q hq => Nat.prime_of_mem_primeFactors hq]
    split_ifs with h
    · exact ⟨le_rfl, fun _ => hDvdIff.mp (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hSlotAdd : (omittedCommonPrimeProduct A B).factorization p ≤ 1 ∧ (1 ≤ (omittedCommonPrimeProduct A B).factorization p →
      5 ≤ p ∧ 1 ≤ A.natAbs.factorization p ∧ 1 ≤ B.natAbs.factorization p ∧
        U.factorization p + V.factorization p + W.factorization p = 0) := by
    rw [omittedCommonPrimeProduct, factorization_prod_primes fun q hq =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1]
    split_ifs with h
    · obtain ⟨hmem, h5, hNotDvd2⟩ := Finset.mem_filter.mp h
      have hpg := Nat.dvd_of_mem_primeFactors hmem
      rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul, hDvdIff] at hNotDvd2
      exact ⟨le_rfl, fun _ => ⟨h5, (hp.dvd_iff_one_le_factorization ha).mp
        (hpg.trans (Nat.gcd_dvd_left _ _)), (hp.dvd_iff_one_le_factorization hb).mp
        (hpg.trans (Nat.gcd_dvd_right _ _)), by omega⟩⟩
    · exact ⟨zero_le_one, fun h => absurd h (by norm_num)⟩
  have hfU : U.factorization p + g.factorization p =
      (if 2 = p then 2 else 0) + 3 * A.natAbs.factorization p := by
    rw [← factorization_pow_mul_pow Nat.prime_two 2 3 ha, ← hU,
      Nat.factorization_mul hU3 hg, Finsupp.add_apply]
  have hMapAux2 : V.factorization p + g.factorization p =
      (if 3 = p then 3 else 0) + 2 * B.natAbs.factorization p := by
    rw [← factorization_pow_mul_pow Nat.prime_three 3 2 hb, ← hV,
      Nat.factorization_mul hV0 hg, Finsupp.add_apply]
  have hResult3 : W.factorization p + g.factorization p = (discriminantForm A B).natAbs.factorization p := by
    rw [← hW, Nat.factorization_mul hWNeZero hg, Finsupp.add_apply]
  have hfg : g.factorization p = min ((2 ^ 2 * A.natAbs ^ 3).factorization p)
      ((3 ^ 3 * B.natAbs ^ 2).factorization p) := by
    rw [show g = Nat.gcd (2 ^ 2 * A.natAbs ^ 3) (3 ^ 3 * B.natAbs ^ 2) from rfl,
      Nat.factorization_gcd hAuxBound3 hTwoLe, Finsupp.inf_apply]
  rw [factorization_pow_mul_pow Nat.prime_two 2 3 ha,
    factorization_pow_mul_pow Nat.prime_three 3 2 hb] at hfg
  have hReduction26 : ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
    rintro ⟨h4, h6⟩
    have hFour2 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization ha).mpr h4)
    have hProduct2 := Int.natCast_dvd.mpr ((hp.pow_dvd_iff_le_factorization hb).mpr h6)
    push_cast at hFour2 hProduct2
    exact hReductionBound p hp ⟨hFour2, hProduct2⟩
  have hK2 : p = 2 → 12 ≤ twoThreePowerFactor.factorization p := by
    rintro rfl
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hK).mp (dvd_mul_right _ _)
  have hThree : p = 3 → 14 ≤ twoThreePowerFactor.factorization p := by
    rintro rfl
    exact (Nat.prime_three.pow_dvd_iff_le_factorization hK).mp (dvd_mul_left _ _)
  have hDivisibility3 : 5 ≤ p → 1 ≤ (discriminantForm A B).natAbs.factorization p →
      (if (p : ℤ) ∣ A then p ^ 2 else p) ∣ conductorAwayFromTwoThree A B := fun h5 hδ =>
    Finset.dvd_prod_of_mem (fun q : ℕ => if (q : ℤ) ∣ A then q ^ 2 else q)
      (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, (hp.dvd_iff_one_le_factorization hd).mpr hδ, hd⟩, h5⟩)
  have hN1 : 5 ≤ p → 1 ≤ (discriminantForm A B).natAbs.factorization p →
      1 ≤ (conductorAwayFromTwoThree A B).factorization p := fun h5 hδ => by
    have h := hDivisibility3 h5 hδ
    split_ifs at h
    · exact (hp.dvd_iff_one_le_factorization hN).mp ((dvd_pow_self p two_ne_zero).trans h)
    · exact (hp.dvd_iff_one_le_factorization hN).mp h
  have hN2 : 5 ≤ p → 1 ≤ (discriminantForm A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 2 ≤ (conductorAwayFromTwoThree A B).factorization p :=
    fun h5 hδ hα => by
      have h := hDivisibility3 h5 hδ
      rw [ite_eq_left ((hDvdFact hA).mpr hα)] at h
      exact (hp.pow_dvd_iff_le_factorization hN).mp h
  have hAB : 5 ≤ p → 1 ≤ (discriminantForm A B).natAbs.factorization p →
      1 ≤ A.natAbs.factorization p → 1 ≤ B.natAbs.factorization p := fun h5 hδ hα =>
    (hDvdFact hB).mp (dvd_B_of_dvd_disc_A hp h5 ((hDvdFact hD).mpr hδ) ((hDvdFact hA).mpr hα))
  have hBA : 5 ≤ p → 1 ≤ (discriminantForm A B).natAbs.factorization p →
      1 ≤ B.natAbs.factorization p → 1 ≤ A.natAbs.factorization p := fun h5 hδ hβ =>
    (hDvdFact hA).mp (dvd_A_of_dvd_disc_B hp h5 ((hDvdFact hD).mpr hδ) ((hDvdFact hB).mpr hβ))
  have hFourBound : p ≠ 4 := by
    rintro rfl
    norm_num at hp
  have hp2 := hp.two_le
  exact local_exponent_inequality (by omega) hMemRadical hSlotAdd hfU hMapAux2 hResult3 hfg hReduction26 hK2 hThree hN1 hN2 hAB hBA

end ArithmeticResults.DiscriminantCounting
