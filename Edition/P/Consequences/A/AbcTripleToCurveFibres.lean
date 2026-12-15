/- Reading edition
Relates a curve's scaled pair 4A³/g and 27B²/g to an abc triple, tracks prime
factorizations, and shows primitive curves are determined by that triple, sign and local
exponent data.
-/

module

public import P.Consequences.C.ConductorCountingArithmeticReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

private theorem discGcd_pos {A : ℤ} (B : ℤ) (hA : A ≠ 0) : 0 < discriminantTermGcd A B :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

private theorem scaledA_mul_gcd (A B : ℤ) : reducedCubicTerm A B * discriminantTermGcd A B = 4 * A ^ 3 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_left _ _

private theorem scaledB_mul_gcd (A B : ℤ) :
    reducedSquareTerm A B * discriminantTermGcd A B = 27 * B ^ 2 := by
  refine Int.ediv_mul_cancel (Int.natCast_dvd.mpr ?_)
  simpa [discriminantTermGcd, Int.natAbs_mul, Int.natAbs_pow] using Nat.gcd_dvd_right _ _

private theorem abcTriple_cases {A B : ℤ} {a b : ℕ} (hA : A ≠ 0) (h : normalizedAbcPair A B = (a, b)) :
    (reducedCubicTerm A B = a ∧ reducedSquareTerm A B = b) ∨ (reducedCubicTerm A B = -b ∧ reducedSquareTerm A B = a + b) ∨
      (reducedCubicTerm A B = -(a + b) ∧ reducedSquareTerm A B = a) := by
  have hWitness : 0 ≤ reducedSquareTerm A B := by
    have h1 := scaledB_mul_gcd A B
    have h2 : (0 : ℤ) < discriminantTermGcd A B := by exact_mod_cast discGcd_pos B hA
    nlinarith [sq_nonneg B]
  unfold normalizedAbcPair reducedDiscriminant at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem factorization_scaledA {A : ℤ} (B : ℤ) (hA : A ≠ 0) (p : ℕ) :
    (4 : ℕ).factorization p + 3 * A.natAbs.factorization p =
      (reducedCubicTerm A B).natAbs.factorization p + (discriminantTermGcd A B).factorization p := by
  have h : (reducedCubicTerm A B).natAbs * discriminantTermGcd A B = 4 * A.natAbs ^ 3 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (scaledA_mul_gcd A B)
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hu : (reducedCubicTerm A B).natAbs ≠ 0 := by
    rintro hu; simp [hu, hA] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hu (discGcd_pos B hA).ne', Nat.factorization_mul
    (by norm_num : (4 : ℕ) ≠ 0) (pow_ne_zero 3 hA'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem factorization_scaledB {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) (p : ℕ) :
    (27 : ℕ).factorization p + 2 * B.natAbs.factorization p =
      (reducedSquareTerm A B).natAbs.factorization p + (discriminantTermGcd A B).factorization p := by
  have h : (reducedSquareTerm A B).natAbs * discriminantTermGcd A B = 27 * B.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs (scaledB_mul_gcd A B)
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hWitness : (reducedSquareTerm A B).natAbs ≠ 0 := by
    rintro hWitness; simp [hWitness, hB] at h
  have := congrArg (fun n => n.factorization p) h
  simp only [Nat.factorization_mul hWitness (discGcd_pos B hA).ne', Nat.factorization_mul
    (by norm_num : (27 : ℕ) ≠ 0) (pow_ne_zero 2 hB'), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  omega

private theorem not_fourth_and_sixth_power {A B : ℤ} (hr : IsMinimalPair A B) (hA : A ≠ 0)
    (hB : B ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ (4 ≤ A.natAbs.factorization p ∧ 6 ≤ B.natAbs.factorization p) := by
  rintro ⟨h4, h6⟩
  refine hr p hp ⟨?_, ?_⟩
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA)).mpr h4
  · rw [← Nat.cast_pow, Int.natCast_dvd]
    exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)).mpr h6

private theorem prime_dvd_gcdRadical_iff {A B : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) {p : ℕ} (hp : p.Prime)
    (h5 : 5 ≤ p) (hqCoprime : ¬ (p : ℤ) ∣ reducedCubicTerm A B * reducedSquareTerm A B * reducedDiscriminant A B) :
    p ∣ omittedCommonPrimeProduct A B ↔ 2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p := by
  have hA' : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  have hB' : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB
  have hu : (reducedCubicTerm A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hqCoprime (((Int.natCast_dvd.mpr h).mul_right _).mul_right _)
  have hWitness : (reducedSquareTerm A B).natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hqCoprime (((Int.natCast_dvd.mpr h).mul_left _).mul_right _)
  have h4 : (4 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hPow27 : (27 : ℕ).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow (show p ∣ 3 ^ 3 by norm_num; exact h))
    omega
  have hc := factorization_scaledA B hA p
  have hs := factorization_scaledB hA hB p
  have hgcd : Nat.gcd A.natAbs B.natAbs ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
  unfold omittedCommonPrimeProduct
  rw [Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hpq⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
    have h1 := (hp.dvd_iff_one_le_factorization hA').mp (hq.1.2.1.trans (Nat.gcd_dvd_left _ _))
    omega
  · rintro ⟨h2, -⟩
    refine ⟨p, ?_, dvd_rfl⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨⟨hp, Nat.dvd_gcd ?_ ?_, hgcd⟩, h5, hqCoprime⟩
    · exact (hp.dvd_iff_one_le_factorization hA').mpr (by omega)
    · exact (hp.dvd_iff_one_le_factorization hB').mpr (by omega)

private theorem eq_of_same_abc_data {A B A' B' : ℤ} (hr : IsMinimalPair A B) (hr' : IsMinimalPair A' B')
    (hA : A ≠ 0) (hB : B ≠ 0) (hA' : A' ≠ 0) (hB' : B' ≠ 0)
    (hu : reducedCubicTerm A B = reducedCubicTerm A' B') (hWitness : reducedSquareTerm A B = reducedSquareTerm A' B')
    (hSign : 0 < B ↔ 0 < B')
    (hProbLower : ∀ p : ℕ, p.Prime →
      (2 ≤ A.natAbs.factorization p ∧ 3 ≤ B.natAbs.factorization p ↔
        2 ≤ A'.natAbs.factorization p ∧ 3 ≤ B'.natAbs.factorization p)) :
    A = A' ∧ B = B' := by
  have hg : discriminantTermGcd A B = discriminantTermGcd A' B' := by
    refine Nat.eq_of_factorization_eq (discGcd_pos B hA).ne' (discGcd_pos B' hA').ne' fun p => ?_
    by_cases hp : p.Prime
    · have := factorization_scaledA B hA p
      have := factorization_scaledA B' hA' p
      have := factorization_scaledB hA hB p
      have := factorization_scaledB hA' hB' p
      have := not_fourth_and_sixth_power hr hA hB hp
      have := not_fourth_and_sixth_power hr' hA' hB' hp
      have := hProbLower p hp
      rw [hu, hWitness] at *
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hIneq2 := scaledA_mul_gcd A B
  have hsq := scaledB_mul_gcd A B
  rw [hu, hWitness, hg, scaledA_mul_gcd] at *
  rw [hg, scaledB_mul_gcd] at hsq
  refine ⟨(Odd.strictMono_pow (by decide : Odd 3)).injective (by linarith), ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : B ^ 2 = B' ^ 2) with h | h <;> omega

theorem abc_triple_fibre_bound : FiberBoundFromPairIdentities := by
  classical
  intro hPullbackData a b s F hF
  set P := (6 * a * b * (a + b)).primeFactors with hPEq
  set T : Finset (ℤ × ℤ) := {((a : ℤ), (b : ℤ)), (-(b : ℤ), (a : ℤ) + b), (-((a : ℤ) + b), (a : ℤ))}
  let key : ℤ × ℤ → (ℤ × ℤ) × Bool × Finset ℕ := fun q =>
    ((reducedCubicTerm q.1 q.2, reducedSquareTerm q.1 q.2), decide (0 < q.2),
      P.filter fun p => 2 ≤ q.1.natAbs.factorization p ∧ 3 ≤ q.2.natAbs.factorization p)
  have hmaps : Set.MapsTo key F
      ((T ×ˢ ((Finset.univ : Finset Bool) ×ˢ P.powerset) : Finset _) : Set _) := by
    intro q hq
    obtain ⟨-, hA, -, -, hab, -⟩ := hF q (Finset.mem_coe.mp hq)
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, Finset.mem_powerset,
      Finset.filter_subset, and_true, key, T, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    exact abcTriple_cases hA hab
  have hinj : Set.InjOn key F := by
    intro q hq q' hq' hAux
    obtain ⟨hr, hA, hB, hD, hab, hs⟩ := hF q (Finset.mem_coe.mp hq)
    obtain ⟨hr', hA', hB', -, hab', hs'⟩ := hF q' (Finset.mem_coe.mp hq')
    simp only [key, Prod.mk.injEq, decide_eq_decide] at hAux
    obtain ⟨⟨hu, hWitness⟩, hSign, hFilter3⟩ := hAux
    have ha := (hPullbackData q.1 q.2 hA hB hD).1
    have hb := (hPullbackData q.1 q.2 hA hB hD).2.1
    rw [hab] at ha hb
    have hn : 6 * a * b * (a + b) ≠ 0 := by positivity
    refine Prod.ext_iff.mpr (eq_of_same_abc_data hr hr' hA hB hA' hB' hu hWitness hSign fun p hp => ?_)
    by_cases hpP : p ∈ P
    · have := congrArg (p ∈ ·) hFilter3
      simpa [hpP] using this
    have hNotDvd2 : ¬ p ∣ 6 * a * b * (a + b) := fun h => hpP (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)
    have h5 : 5 ≤ p := by
      have h2 : p ≠ 2 := by rintro rfl; exact hNotDvd2 ⟨3 * a * b * (a + b), by ring⟩
      have h3 : p ≠ 3 := by rintro rfl; exact hNotDvd2 ⟨2 * a * b * (a + b), by ring⟩
      have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
      have := hp.two_le
      omega
    have hqCoprime : ¬ (p : ℤ) ∣ reducedCubicTerm q.1 q.2 * reducedSquareTerm q.1 q.2 * reducedDiscriminant q.1 q.2 := by
      intro h
      apply hNotDvd2
      have hProdBound : reducedCubicTerm q.1 q.2 * reducedSquareTerm q.1 q.2 * reducedDiscriminant q.1 q.2 =
          ((a * b * (a + b) : ℕ) : ℤ) ∨
          reducedCubicTerm q.1 q.2 * reducedSquareTerm q.1 q.2 * reducedDiscriminant q.1 q.2 =
          -((a * b * (a + b) : ℕ) : ℤ) := by
        unfold reducedDiscriminant
        rcases abcTriple_cases hA hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> push_cast
        · left; ring
        · right; ring
        · left; ring
      have : p ∣ a * b * (a + b) := by
        rcases hProdBound with h' | h' <;> rw [h'] at h
        · exact Int.natCast_dvd_natCast.mp h
        · exact Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
      exact this.trans ⟨6, by ring⟩
    have hqPrimeCoprime : ¬ (p : ℤ) ∣ reducedCubicTerm q'.1 q'.2 * reducedSquareTerm q'.1 q'.2 * reducedDiscriminant q'.1 q'.2 := by
      simpa only [reducedDiscriminant, hu, hWitness] using hqCoprime
    rw [← prime_dvd_gcdRadical_iff hA hB hp h5 hqCoprime, ← prime_dvd_gcdRadical_iff hA' hB' hp h5 hqPrimeCoprime, hs, hs']
  calc F.card ≤ (T ×ˢ (Finset.univ ×ˢ P.powerset)).card :=
        Finset.card_le_card_of_injOn key hmaps hinj
    _ ≤ 3 * (2 * 2 ^ P.card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
          Finset.card_powerset]
        exact Nat.mul_le_mul_right _ Finset.card_le_three
    _ = 6 * 2 ^ P.card := by ring

end ArithmeticResults.DiscriminantCounting
