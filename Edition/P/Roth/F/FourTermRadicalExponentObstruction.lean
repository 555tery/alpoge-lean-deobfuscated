/- Reading edition
Constructs primitive four-term zero sums from consecutive cubes and bounds their radicals
to rule out the stated inequality for every exponent below three.
-/

module
public import P.Roth.R.RadicalExponentCorollary

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open StatementData ArithmeticResults Filter

private lemma natural_radical_pos (a : ℕ) : 0 < abcRadical a :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma natural_radical_le_self {a : ℕ} (ha : 0 < a) : abcRadical a ≤ a :=
  Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)

private lemma natural_radical_mul_le (a b : ℕ) : abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul]; exact Nat.le_mul_of_pos_right _ (natural_radical_pos b)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [mul_zero]; exact Nat.le_mul_of_pos_left _ (natural_radical_pos a)
  unfold abcRadical
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma natural_radical_pow_le_base {a : ℕ} (ha : 0 < a) {k : ℕ} (hk : k ≠ 0) : abcRadical (a ^ k) ≤ a := by
  unfold abcRadical
  rw [Nat.primeFactors_pow a hk]
  exact natural_radical_le_self ha

private def consecutiveCubeTuple (m : ℕ) : Fin 4 → ℤ := ![1, (m : ℤ) ^ 3, 3 * m * (m + 1), -((m : ℤ) + 1) ^ 3]

private lemma cube_tuple_zero (m : ℕ) : consecutiveCubeTuple m 0 = 1 := rfl
private lemma cube_tuple_one (m : ℕ) : consecutiveCubeTuple m 1 = (m : ℤ) ^ 3 := rfl
private lemma cube_tuple_two (m : ℕ) : consecutiveCubeTuple m 2 = 3 * m * (m + 1) := rfl
private lemma cube_tuple_three (m : ℕ) : consecutiveCubeTuple m 3 = -((m : ℤ) + 1) ^ 3 := rfl

private lemma cube_tuple_sum_eq_zero (m : ℕ) : ∑ i, consecutiveCubeTuple m i = 0 := by
  rw [Fin.sum_univ_four, cube_tuple_zero, cube_tuple_one, cube_tuple_two, cube_tuple_three]
  ring

private lemma cube_tuple_gcd_eq_one (m : ℕ) : Finset.univ.gcd (consecutiveCubeTuple m) = 1 := by
  have h : Finset.univ.gcd (consecutiveCubeTuple m) ∣ 1 := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := consecutiveCubeTuple m) (Finset.mem_univ 0)
    rwa [cube_tuple_zero] at this
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one h

private lemma cube_tuple_pos_of_ne_three {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) (hi : i ≠ 3) : 0 < consecutiveCubeTuple m i := by
  have h0 : (0 : ℤ) < m := by exact_mod_cast hm
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 4)) = 0 from rfl, cube_tuple_zero]; norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 4)) = 1 from rfl, cube_tuple_one]; exact pow_pos h0 3
  · rw [show ((⟨2, by norm_num⟩ : Fin 4)) = 2 from rfl, cube_tuple_two]; positivity
  · exact absurd rfl hi

private lemma cube_tuple_subsum_pos {m : ℕ} (hm : 1 ≤ m) (t : Finset (Fin 4)) (ht : t.Nonempty)
    (h3 : (3 : Fin 4) ∉ t) : 0 < ∑ i ∈ t, consecutiveCubeTuple m i :=
  Finset.sum_pos (fun i hi => cube_tuple_pos_of_ne_three hm i (fun h => h3 (h ▸ hi))) ht

private lemma cube_tuple_no_vanishing_subsum {m : ℕ} (hm : 1 ≤ m) :
    ArithmeticResults.NoVanishingSubsum (consecutiveCubeTuple m) := by
  intro s hs hsu
  by_cases h3 : (3 : Fin 4) ∈ s
  · have hc : sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      exact hsu ((Finset.compl_eq_empty_iff s).mp h)
    have hpos := cube_tuple_subsum_pos hm sᶜ hc (fun h => (Finset.mem_compl.mp h) h3)
    have hAdd2 := Finset.sum_compl_add_sum s (consecutiveCubeTuple m)
    rw [cube_tuple_sum_eq_zero] at hAdd2
    intro h0
    rw [h0] at hAdd2
    linarith
  · exact (cube_tuple_subsum_pos hm s hs h3).ne'

private lemma cube_tuple_prod_nat_abs (m : ℕ) :
    (∏ j, consecutiveCubeTuple m j).natAbs = 3 * m ^ 4 * (m + 1) ^ 4 := by
  have h : ∏ j, consecutiveCubeTuple m j = -((3 * m ^ 4 * (m + 1) ^ 4 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_four, cube_tuple_zero, cube_tuple_one, cube_tuple_two, cube_tuple_three]
    push_cast
    ring
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]

private lemma cube_tuple_radical_le {k : ℕ} (hk : 1 ≤ k) :
    abcRadical (∏ j, consecutiveCubeTuple (4 ^ k - 1) j).natAbs ≤ 6 * (4 ^ k - 1) := by
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 4 ^ k - 1 + 1 = 4 ^ k := by omega
  have hm0 : 0 < 4 ^ k - 1 := by omega
  have h2 : abcRadical ((4 ^ k - 1 + 1) ^ 4) ≤ 2 := by
    rw [hm1, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact natural_radical_pow_le_base (by norm_num) (by positivity)
  rw [cube_tuple_prod_nat_abs]
  calc abcRadical (3 * (4 ^ k - 1) ^ 4 * (4 ^ k - 1 + 1) ^ 4)
      ≤ abcRadical (3 * (4 ^ k - 1) ^ 4) * abcRadical ((4 ^ k - 1 + 1) ^ 4) := natural_radical_mul_le _ _
    _ ≤ (abcRadical 3 * abcRadical ((4 ^ k - 1) ^ 4)) * 2 := Nat.mul_le_mul (natural_radical_mul_le _ _) h2
    _ ≤ (3 * (4 ^ k - 1)) * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (natural_radical_le_self (by norm_num))
          (natural_radical_pow_le_base hm0 (by norm_num)))
    _ = 6 * (4 ^ k - 1) := by ring

theorem four_term_bound_fails_below_three : FourTermExponentLowerBound := by
  intro κ C hκ hN
  set κ' := max κ 0
  set C' := max C 1
  have hδ : 0 < 3 - κ' := by
    have := max_lt hκ (by norm_num : (0 : ℝ) < 3)
    linarith
  have hScaleAux2 : Tendsto (fun k : ℕ => ((4 ^ k - 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    have : k < 4 ^ k := Nat.lt_pow_self (by norm_num : 1 < 4)
    exact_mod_cast (by omega : k ≤ 4 ^ k - 1)
  obtain ⟨k, hkBound5, hPowLe⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hδ).comp hScaleAux2).eventually_gt_atTop (C' * 6 ^ κ'))).exists
  simp only [Function.comp_apply] at hPowLe
  have h4 : 4 ≤ 4 ^ k := le_self_pow (by norm_num : (1 : ℕ) ≤ 4) (by omega : k ≠ 0)
  have hm1 : 1 ≤ 4 ^ k - 1 := by omega
  have hMemRadical := cube_tuple_radical_le hkBound5
  have h := hN (consecutiveCubeTuple (4 ^ k - 1)) (cube_tuple_sum_eq_zero _) (cube_tuple_gcd_eq_one _)
    (cube_tuple_no_vanishing_subsum hm1) 1
  rw [cube_tuple_one] at h
  set m := 4 ^ k - 1
  set R : ℝ := (abcRadical (∏ j, consecutiveCubeTuple m j).natAbs : ℝ) with hR
  have hx0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact Nat.one_le_cast.mpr (natural_radical_pos _)
  have hScaleIdentity : R ≤ 6 * (m : ℝ) := by rw [hR]; exact_mod_cast hMemRadical
  have hOneLe2 : (1 : ℝ) ≤ C' := le_max_right _ _
  have habs : |(((m : ℤ) ^ 3 : ℤ) : ℝ)| = (m : ℝ) ^ 3 := by
    push_cast
    exact abs_of_nonneg (by positivity)
  rw [habs] at h
  have e1 : R ^ κ ≤ R ^ κ' := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
  have e2 : R ^ κ' ≤ (6 * (m : ℝ)) ^ κ' := Real.rpow_le_rpow (by linarith) hScaleIdentity (le_max_right _ _)
  have e3 : (6 * (m : ℝ)) ^ κ' = 6 ^ κ' * (m : ℝ) ^ κ' := Real.mul_rpow (by norm_num) hx0.le
  have hEstimate12 : C * R ^ κ ≤ C' * R ^ κ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
  have hRelBound : (m : ℝ) ^ 3 = (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' := by
    rw [← Real.rpow_add hx0, sub_add_cancel, ← Real.rpow_natCast]
    norm_num
  have hpos : 0 < (m : ℝ) ^ κ' := Real.rpow_pos_of_pos hx0 _
  have key : (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' ≤ (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by
    calc (m : ℝ) ^ (3 - κ') * (m : ℝ) ^ κ' = (m : ℝ) ^ 3 := hRelBound.symm
      _ ≤ C * R ^ κ := h
      _ ≤ C' * R ^ κ := hEstimate12
      _ ≤ C' * R ^ κ' := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ ≤ C' * ((6 * (m : ℝ)) ^ κ') := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = (C' * 6 ^ κ') * (m : ℝ) ^ κ' := by rw [e3]; ring
  have := le_of_mul_le_mul_right key hpos
  linarith

end ArithmeticCore.Roth2.Subspace2
