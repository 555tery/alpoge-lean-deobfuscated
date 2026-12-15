/- Reading edition
Bounds primitive curves with bounded discriminant but |A|³ exceeding X² by feeding them
into the conductor counting bound, using that large primes dividing A and Δ give p²
dividing Δ.
-/

module

public import P.Consequences.D.DiscriminantLatticeCountReductions

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

open Real

private theorem sq_dvd_disc_of_dvd_A {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ discriminantForm A B) : (p : ℤ) ^ 2 ∣ discriminantForm A B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hACube : (p : ℤ) ^ 2 ∣ A ^ 3 := (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hA 3)
  have hpDvdScaledBSq : (p : ℤ) ∣ 27 * B ^ 2 := by
    have := dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA (by norm_num : 3 ≠ 0)) 4)
    simpa [discriminantForm] using this
  have hB : (p : ℤ) ∣ B := by
    rcases hpz.dvd_or_dvd hpDvdScaledBSq with h | h
    · have hPow27 : p ∣ 3 ^ 3 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow hPow27)
      omega
    · exact hpz.dvd_of_dvd_pow h
  exact dvd_add (dvd_mul_of_dvd_right hACube 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)

private theorem radical_dvd_discriminant_nat_abs {A B : ℤ} (hD : discriminantForm A B ≠ 0) :
    conductorAwayFromTwoThree A B ∣ (discriminantForm A B).natAbs := by
  set N := (discriminantForm A B).natAbs
  have hN : N ≠ 0 := Int.natAbs_ne_zero.mpr hD
  calc conductorAwayFromTwoThree A B ∣ ∏ p ∈ N.primeFactors with 5 ≤ p, p ^ N.factorization p := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        obtain ⟨⟨hpp, hNotDvd, -⟩, h5⟩ := Finset.mem_filter.mp hp |>.imp_left Nat.mem_primeFactors.mp
        split_ifs with hA
        · have hsq := Int.natAbs_dvd_natAbs.mpr
            (sq_dvd_disc_of_dvd_A hpp h5 hA (Int.ofNat_dvd_left.mpr hNotDvd))
          rw [Int.natAbs_pow, Int.natAbs_natCast] at hsq
          exact pow_dvd_pow p ((hpp.pow_dvd_iff_le_factorization hN).mp hsq)
        · exact dvd_pow_self p (hpp.factorization_pos_of_dvd hN hNotDvd).ne'
    _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    _ = N := Nat.prod_factorization_pow_eq_self hN

private theorem large_A_curve_counted {σ A B : ℤ} {X : ℝ} (hσ : σ = 1 ∨ σ = -1) (hX : 1 ≤ X)
    (hReductionBound : IsMinimalPair A B) (hpos : 0 < σ * discriminantForm A B)
    (hle : ((σ * discriminantForm A B : ℤ) : ℝ) ≤ X) (hA : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    IsLargeHeightConductorPair X (X ^ 2) A B := by
  have habs : |discriminantForm A B| = σ * discriminantForm A B := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hDX : ((|discriminantForm A B| : ℤ) : ℝ) ≤ X := habs ▸ hle
  have hXSq : X ≤ X ^ 2 := by nlinarith
  have hD0 : discriminantForm A B ≠ 0 := by rintro h; simp [h] at hpos
  push_cast at hA
  have hNonneg : A ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, abs_zero] at hA
    nlinarith
  have hB0 : B ≠ 0 := by
    rintro rfl
    have h4 : |discriminantForm A 0| = 4 * |A| ^ 3 := by simp [discriminantForm, abs_mul, abs_pow]
    rw [h4] at hDX
    push_cast at hDX
    nlinarith [pow_nonneg (abs_nonneg (A : ℝ)) 3]
  refine ⟨hReductionBound, hNonneg, hB0, hD0, ?_, ?_⟩
  · have h1 : conductorAwayFromTwoThree A B ≤ (discriminantForm A B).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hD0) (radical_dvd_discriminant_nat_abs hD0)
    calc (conductorAwayFromTwoThree A B : ℝ) ≤ ((discriminantForm A B).natAbs : ℝ) := by exact_mod_cast h1
      _ = ((|discriminantForm A B| : ℤ) : ℝ) := by rw [Nat.cast_natAbs]
      _ ≤ X := hDX
  · calc X ^ 2 ≤ |(A : ℝ)| ^ 3 := hA.le
      _ = ((A.natAbs ^ 3 : ℕ) : ℝ) := by push_cast [Nat.cast_natAbs]; rfl
      _ ≤ coefficientHeight A B := by exact_mod_cast le_max_left _ _

theorem large_A_tail_bound : DiscriminantTailFromLargeHeight := by
  intro C hC σ hσ n X hX S hS
  have hXZero : 0 < X := zero_lt_one.trans_le hX
  have hbound := hC n X (X ^ 2) hX (one_le_pow₀ hX) S fun q hq =>
    large_A_curve_counted hσ hX (hS q hq).1 (hS q hq).2.1 (hS q hq).2.2.1 (hS q hq).2.2.2
  calc (S.card : ℝ) ≤ C n * X ^ (1 + 1 / ((n : ℝ) + 1)) * (X ^ 2) ^ (-(1 : ℝ) / 6) := hbound
    _ = C n * X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) := by
      rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul hXZero.le, ← rpow_add hXZero]
      congr 2
      push_cast
      ring

end ArithmeticResults.DiscriminantCounting
