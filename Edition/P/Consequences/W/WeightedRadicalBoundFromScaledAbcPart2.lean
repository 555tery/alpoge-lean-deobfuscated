/- Reading edition
Analyzes prime exponents and handles zero coordinates separately to derive a weighted
radical power bound from a gcd-scaled abc inequality for fourth-sixth primitive pairs.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

public section

namespace ArithmeticResults

open StatementData Real

private theorem natural_radical_factorization (m p : ℕ) :
    (abcRadical m).factorization p = if p ∈ m.primeFactors then 1 else 0 := by
  unfold abcRadical
  rw [Nat.factorization_prod fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]]
  exact Finset.sum_ite_eq' _ _ _

private theorem natural_radical_ne_zero (m : ℕ) : abcRadical m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq => (Nat.prime_of_mem_primeFactors hq).ne_zero

private theorem weighted_radical_ne_zero (x k : ℤ) : weightedRadical x k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => by
    have := (Nat.prime_of_mem_primeFactors hq).pos
    split_ifs <;> positivity

private theorem weighted_radical_factorization (x k : ℤ) {p : ℕ} (hp : p.Prime) :
    (weightedRadical x k).factorization p =
      if p ∈ k.natAbs.primeFactors then (if (p : ℤ) ∣ x then 2 else 1) else 0 := by
  unfold weightedRadical
  rw [Nat.factorization_prod fun q hq => by
      have := (Nat.prime_of_mem_primeFactors hq).pos
      split_ifs <;> positivity,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl fun q hq => by
    have hq' := Nat.prime_of_mem_primeFactors hq
    show _ = if q = p then (if (q : ℤ) ∣ x then 2 else 1) else 0
    by_cases h2 : q = p
    · subst h2
      by_cases h1 : (q : ℤ) ∣ x <;> simp [h1, Nat.factorization_pow, hq'.factorization]
    · by_cases h1 : (q : ℤ) ∣ x <;>
        simp [h1, h2, Nat.factorization_pow, hq'.factorization]]
  exact Finset.sum_ite_eq' _ _ _

private theorem mem_prime_factors_nat_abs_iff_dvd {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∈ k.natAbs.primeFactors ↔ (p : ℤ) ∣ k := by
  rw [Nat.mem_primeFactors, Int.ofNat_dvd_left]
  exact ⟨fun h => h.2.1, fun h => ⟨hp, h, Int.natAbs_ne_zero.mpr hk⟩⟩

private theorem weighted_radical_factor_of_dvd (x : ℤ) {k : ℤ} (hk : k ≠ 0) {p : ℕ} (hp : p.Prime)
    (hpk : (p : ℤ) ∣ k) : (weightedRadical x k).factorization p = if (p : ℤ) ∣ x then 2 else 1 := by
  rw [weighted_radical_factorization x k hp]
  simp [(mem_prime_factors_nat_abs_iff_dvd hk hp).2 hpk]

private theorem int_pow_dvd_iff_le_factorization {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime)
    (n : ℕ) : (p : ℤ) ^ n ∣ x ↔ n ≤ x.natAbs.factorization p := by
  rw [← Nat.cast_pow, Int.ofNat_dvd_left]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)

private theorem int_prime_dvd_iff_factorization_pos {x : ℤ} (hx : x ≠ 0) {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ∣ x ↔ 1 ≤ x.natAbs.factorization p := by
  simpa using int_pow_dvd_iff_le_factorization hx hp 1

private theorem gcd_mul_radical_dvd_weighted_product {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hk : x ^ 3 - y ^ 2 ≠ 0)
    (hReductionBound : IsFourthSixthPrimitive x y) {Q : ℤ} (hQ : Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2)) :
    Int.gcd (x ^ 3) (-y ^ 2) * abcRadical Q.natAbs ∣ x.natAbs * y.natAbs * weightedRadical x (x ^ 3 - y ^ 2) := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hG : Int.gcd (x ^ 3) (-y ^ 2) = Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) := by
    simp [Int.gcd, Int.natAbs_pow]
  rw [hG]
  have hC := weighted_radical_ne_zero x (x ^ 3 - y ^ 2)
  have hR := natural_radical_ne_zero Q.natAbs
  have hg : Nat.gcd (x.natAbs ^ 3) (y.natAbs ^ 2) ≠ 0 := Nat.gcd_ne_zero_left (pow_ne_zero 3 hX)
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hg hR)
    (mul_ne_zero (mul_ne_zero hX hY) hC)).mp fun p hp => ?_
  rw [Nat.factorization_mul hg hR, Nat.factorization_mul (mul_ne_zero hX hY) hC,
    Nat.factorization_mul hX hY,
    Nat.factorization_gcd (pow_ne_zero 3 hX) (pow_ne_zero 2 hY)]
  simp only [Finsupp.add_apply, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul, natural_radical_factorization]
  have hxa := int_prime_dvd_iff_factorization_pos hx hp
  have hyb := int_prime_dvd_iff_factorization_pos hy hp
  have hab : ¬ (4 ≤ x.natAbs.factorization p ∧ 6 ≤ y.natAbs.factorization p) := fun h =>
    hReductionBound p hp ⟨(int_pow_dvd_iff_le_factorization hx hp 4).2 h.1,
      (int_pow_dvd_iff_le_factorization hy hp 6).2 h.2⟩
  have hpr := Nat.prime_iff_prime_int.mp hp
  by_cases hpk : (p : ℤ) ∣ x ^ 3 - y ^ 2
  · have hc := weighted_radical_factor_of_dvd x hk hp hpk
    have h1 : 1 ≤ (weightedRadical x (x ^ 3 - y ^ 2)).factorization p := by rw [hc]; split_ifs <;> omega
    have h2 : 1 ≤ x.natAbs.factorization p → (weightedRadical x (x ^ 3 - y ^ 2)).factorization p = 2 :=
      fun h => by rw [hc]; simp [hxa.2 h]
    by_cases hm : p ∈ Q.natAbs.primeFactors <;> simp only [hm, ite_true, ite_false] <;> omega
  · have hnab : ¬ (1 ≤ x.natAbs.factorization p ∧ 1 ≤ y.natAbs.factorization p) := fun h =>
      hpk (dvd_sub (dvd_pow (hxa.2 h.1) (by norm_num)) (dvd_pow (hyb.2 h.2) (by norm_num)))
    have hm' : p ∈ Q.natAbs.primeFactors →
        1 ≤ x.natAbs.factorization p ∨ 1 ≤ y.natAbs.factorization p := fun h => by
      have hpQ : (p : ℤ) ∣ Q := Int.ofNat_dvd_left.2 (Nat.dvd_of_mem_primeFactors h)
      rcases hpr.dvd_or_dvd (hpQ.trans hQ) with h' | h'
      · rcases hpr.dvd_or_dvd h' with h'' | h''
        · exact Or.inl (hxa.1 (hpr.dvd_of_dvd_pow h''))
        · exact Or.inr (hyb.1 (hpr.dvd_of_dvd_pow h''))
      · exact absurd h' hpk
    by_cases hm : p ∈ Q.natAbs.primeFactors
    · have := hm' hm
      simp only [hm, ite_true]
      omega
    · simp only [hm, ite_false]
      omega

private theorem sq_dvd_weighted_pow_of_x_zero {y : ℤ} (hy : y ≠ 0) (hReductionBound : IsFourthSixthPrimitive 0 y) :
    y.natAbs ^ 2 ∣ weightedRadical 0 (0 ^ 3 - y ^ 2) ^ 5 := by
  have hY : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hk : (0 : ℤ) ^ 3 - y ^ 2 ≠ 0 := by simpa using hy
  have hC := weighted_radical_ne_zero 0 ((0 : ℤ) ^ 3 - y ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hY) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hb : y.natAbs.factorization p ≤ 5 := by
    by_contra h
    exact hReductionBound p hp ⟨dvd_zero _, (int_pow_dvd_iff_le_factorization hy hp 6).2 (by omega)⟩
  by_cases hpy : (p : ℤ) ∣ y
  · have hpk : (p : ℤ) ∣ (0 : ℤ) ^ 3 - y ^ 2 := dvd_sub (dvd_zero _) (dvd_pow hpy (by norm_num))
    rw [weighted_radical_factor_of_dvd 0 hk hp hpk]
    simp only [dvd_zero, ite_true]
    omega
  · have := (int_prime_dvd_iff_factorization_pos hy hp).not.mp hpy
    omega

private theorem cube_dvd_weighted_pow_of_y_zero {x : ℤ} (hx : x ≠ 0) (hReductionBound : IsFourthSixthPrimitive x 0) :
    x.natAbs ^ 3 ∣ weightedRadical x (x ^ 3 - 0 ^ 2) ^ 5 := by
  have hX : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  have hk : x ^ 3 - (0 : ℤ) ^ 2 ≠ 0 := by simpa using hx
  have hC := weighted_radical_ne_zero x (x ^ 3 - (0 : ℤ) ^ 2)
  refine (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 3 hX) (pow_ne_zero 5 hC)).mp
    fun p hp => ?_
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have ha : x.natAbs.factorization p ≤ 3 := by
    by_contra h
    exact hReductionBound p hp ⟨(int_pow_dvd_iff_le_factorization hx hp 4).2 (by omega), dvd_zero _⟩
  by_cases hpx : (p : ℤ) ∣ x
  · have hpk : (p : ℤ) ∣ x ^ 3 - (0 : ℤ) ^ 2 := dvd_sub (dvd_pow hpx (by norm_num)) (dvd_zero _)
    rw [weighted_radical_factor_of_dvd x hk hp hpk]
    simp only [hpx, ite_true]
    omega
  · have := (int_prime_dvd_iff_factorization_pos hx hp).not.mp hpx
    omega

private theorem radical_bound_of_le_fifth_pow {M Q K ε : ℝ} (hM : 0 ≤ M) (hQ : 1 ≤ Q) (hK : 1 ≤ K)
    (hε : 0 < ε) (hEpsSmall : ε < 1 / 5) (h : M ≤ Q ^ 5) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  calc M ^ ((1 - 5 * ε) / 6) ≤ (Q ^ (5 : ℝ)) ^ ((1 - 5 * ε) / 6) := by
        refine Real.rpow_le_rpow hM ?_ he
        rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h
    _ = Q ^ (5 * ((1 - 5 * ε) / 6)) := by rw [← Real.rpow_mul (by linarith)]
    _ ≤ Q ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    _ ≤ K * Q ^ (1 + ε) := le_mul_of_one_le_left (by positivity) hK

private theorem radical_bound_of_sixth_pow_le {M P Q K ε : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hε : 0 < ε) (hTwoPLe : P ^ 6 ≤ M ^ 5) (h : M ≤ K * (P * Q) ^ (1 + ε)) :
    M ^ ((1 - 5 * ε) / 6) ≤ K * Q ^ (1 + ε) := by
  have hP' : P ≤ M ^ ((5 : ℝ) / 6) := by
    have h1 : P = (P ^ 6) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP]; norm_num
    have h2 : M ^ ((5 : ℝ) / 6) = (M ^ 5) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow (by positivity) hTwoPLe (by norm_num)
  have hsplit : M = M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) := by
    rw [← Real.rpow_add hM, show (1 - 5 * ε) / 6 + 5 * (1 + ε) / 6 = 1 by ring, Real.rpow_one]
  have hPowBound8 : P ^ (1 + ε) ≤ M ^ (5 * (1 + ε) / 6) :=
    calc P ^ (1 + ε) ≤ (M ^ ((5 : ℝ) / 6)) ^ (1 + ε) := Real.rpow_le_rpow hP hP' (by linarith)
      _ = M ^ (5 * (1 + ε) / 6) := by rw [← Real.rpow_mul hM.le]; ring_nf
  have hB : 0 < M ^ (5 * (1 + ε) / 6) := Real.rpow_pos_of_pos hM _
  refine le_of_mul_le_mul_right ?_ hB
  calc M ^ ((1 - 5 * ε) / 6) * M ^ (5 * (1 + ε) / 6) = M := hsplit.symm
    _ ≤ K * (P * Q) ^ (1 + ε) := h
    _ = K * (P ^ (1 + ε) * Q ^ (1 + ε)) := by rw [Real.mul_rpow hP hQ]
    _ ≤ K * (M ^ (5 * (1 + ε) / 6) * Q ^ (1 + ε)) := by gcongr
    _ = K * Q ^ (1 + ε) * M ^ (5 * (1 + ε) / 6) := by ring

theorem gcd_scaled_abc_implies_radical_bound : GcdScaledAbcImpliesRadicalPowerBound := by
  intro ε K hε hEpsSmall hK habc x y hNonzero hReductionBound
  have hk : x ^ 3 - y ^ 2 ≠ 0 := sub_ne_zero.mpr hNonzero
  have hCNonneg := weighted_radical_ne_zero x (x ^ 3 - y ^ 2)
  have hQLower : (1 : ℝ) ≤ weightedRadical x (x ^ 3 - y ^ 2) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hCNonneg
  have hMBound : (0 : ℤ) < max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| :=
    lt_of_lt_of_le (abs_pos.mpr hk) (le_max_right _ _)
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by rintro rfl; exact hNonzero rfl
    refine radical_bound_of_le_fifth_pow (by exact_mod_cast hMBound.le) hQLower hK hε hEpsSmall ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hCNonneg) 5) (sq_dvd_weighted_pow_of_x_zero hy hReductionBound)
    have hScaleEq11 : max (max (|(0 : ℤ)| ^ 3) (y ^ 2)) |(0 : ℤ) ^ 3 - y ^ 2| =
        ((y.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow, sq_abs, sq_nonneg]
    rw [hScaleEq11]
    exact_mod_cast hd
  by_cases hy : y = 0
  · subst hy
    refine radical_bound_of_le_fifth_pow (by exact_mod_cast hMBound.le) hQLower hK hε hEpsSmall ?_
    have hd := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hCNonneg) 5) (cube_dvd_weighted_pow_of_y_zero hx hReductionBound)
    have hScaleEq11 : max (max (|x| ^ 3) ((0 : ℤ) ^ 2)) |x ^ 3 - (0 : ℤ) ^ 2| =
        ((x.natAbs ^ 3 : ℕ) : ℤ) := by
      push_cast
      simp [abs_pow]
    rw [hScaleEq11]
    exact_mod_cast hd
  have hEstimate46 := habc (x ^ 3) (-y ^ 2) (x ^ 3 - y ^ 2) (pow_ne_zero 3 hx)
    (neg_ne_zero.mpr (pow_ne_zero 2 hy)) hk (by ring)
  have hgx : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ x ^ 3 := Int.gcd_dvd_left ..
  have hgy : ((Int.gcd (x ^ 3) (-y ^ 2) : ℕ) : ℤ) ∣ -y ^ 2 := Int.gcd_dvd_right ..
  have hg1 : 1 ≤ Int.gcd (x ^ 3) (-y ^ 2) := Int.gcd_pos_of_ne_zero_left _ (pow_ne_zero 3 hx)
  have hAux : ∀ Q : ℤ, Q ∣ x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) →
      Int.gcd (x ^ 3) (-y ^ 2) * abcRadical Q.natAbs ∣
        x.natAbs * y.natAbs * weightedRadical x (x ^ 3 - y ^ 2) :=
    fun Q hQ => gcd_mul_radical_dvd_weighted_product hx hy hk hReductionBound hQ
  generalize Int.gcd (x ^ 3) (-y ^ 2) = g at hEstimate46 hgx hgy hg1 hAux
  have hgk : (g : ℤ) ∣ x ^ 3 - y ^ 2 := by
    have := dvd_add hgx hgy
    rwa [← sub_eq_add_neg] at this
  have hA := Int.ediv_mul_cancel hgx
  have hB := Int.ediv_mul_cancel hgy
  have hC := Int.ediv_mul_cancel hgk
  have hDvd10 : x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) * ((x ^ 3 - y ^ 2) / (g : ℤ)) ∣
      x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) := by
    refine ⟨-((g : ℤ) ^ 3), ?_⟩
    calc x ^ 3 * y ^ 2 * (x ^ 3 - y ^ 2) =
        -((x ^ 3 / (g : ℤ) * g) * (-y ^ 2 / (g : ℤ) * g) * ((x ^ 3 - y ^ 2) / (g : ℤ) * g)) := by
          rw [hA, hB, hC]; ring
      _ = _ := by ring
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero
    (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)) hCNonneg)) (hAux _ hDvd10)
  simp only [abs_pow, abs_neg, sq_abs] at hEstimate46
  have hCubeMono : (x.natAbs : ℝ) ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
  have hYAux : (y.natAbs : ℝ) ^ 2 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    rw [Nat.cast_natAbs]
    exact_mod_cast (sq_abs y).le.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hMNonneg3 : (0 : ℝ) < ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
    exact_mod_cast hMBound
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  refine radical_bound_of_sixth_pow_le (P := (x.natAbs : ℝ) * y.natAbs) hMNonneg3
    (by positivity) (by positivity) (by linarith) hε ?_ ?_
  · calc ((x.natAbs : ℝ) * y.natAbs) ^ 6 = ((x.natAbs : ℝ) ^ 3) ^ 2 * ((y.natAbs : ℝ) ^ 2) ^ 3 := by
          ring
      _ ≤ M ^ 2 * M ^ 3 := by gcongr
      _ = M ^ 5 := by ring
  · have hgAux16 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    calc _ ≤ _ := hEstimate46
      _ = K * ((g : ℝ) * (abcRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by ring
      _ ≤ K * ((g : ℝ) ^ (1 + ε) *    (abcRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ) ^ (1 + ε)) := by
        gcongr
        exact Real.self_le_rpow_of_one_le hgAux16 (by linarith)
      _ = K * ((g : ℝ) * (abcRadical (x ^ 3 / (g : ℤ) * (-y ^ 2 / (g : ℤ)) *
          ((x ^ 3 - y ^ 2) / (g : ℤ))).natAbs : ℝ)) ^ (1 + ε) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ K * ((x.natAbs : ℝ) * y.natAbs * weightedRadical x (x ^ 3 - y ^ 2)) ^ (1 + ε) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by linarith))
          (by linarith)
        exact_mod_cast hle

end ArithmeticResults
