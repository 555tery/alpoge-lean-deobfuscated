/- Reading edition
Shows that a prime p ≥ 5 dividing both short Weierstrass duplication polynomials at
coprime integers forces a repeated cubic root modulo p, proving p never divides their gcd
outside singular reductions.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

namespace ArithmeticResults

open WeierstrassCurve

private theorem prime_dvd_dupMap_implies_double_root {A B a b : ℤ} {p : ℕ} (hp : p.Prime) (hFifth : 5 ≤ p)
    (hab : IsCoprime a b) (hU : (p : ℤ) ∣ duplicationForms A B ![a, b] 0)
    (hV : (p : ℤ) ∣ duplicationForms A B ![a, b] 1) :
    ¬ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 ∧
      (p : ℤ) ∣ 3 * a ^ 2 + A * b ^ 2 := by
  have hpPrimeInt : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  simp only [duplicationForms, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_id] at hU hV
  have hb : ¬ (p : ℤ) ∣ b := by
    intro hb
    have ha4 : (p : ℤ) ∣ a ^ 4 := by
      have : a ^ 4 = (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
          b * (2 * A * a ^ 2 * b + 8 * B * a * b ^ 2 - A ^ 2 * b ^ 3) := by ring
      rw [this]
      exact dvd_add hU (dvd_mul_of_dvd_left hb _)
    exact hpPrimeInt.not_isUnit (hab.isUnit_of_dvd' (hpPrimeInt.dvd_of_dvd_pow ha4) hb)
  have hF : (p : ℤ) ∣ a ^ 3 + A * a * b ^ 2 + B * b ^ 3 := by
    rcases hpPrimeInt.dvd_or_dvd hV with hFourB | hF
    · rcases hpPrimeInt.dvd_or_dvd hFourB with h4 | h
      · have : p ∣ 4 := by exact_mod_cast h4
        exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)
      · exact absurd h hb
    · exact hF
  refine ⟨hb, hF, hpPrimeInt.dvd_of_dvd_pow (n := 2) ?_⟩
  have : (3 * a ^ 2 + A * b ^ 2) ^ 2 =
      (a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4) +
        8 * a * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by ring
  rw [this]
  exact dvd_add hU (dvd_mul_of_dvd_right hF _)

private theorem rat_p_integral_and_dvd_of_mul_pow {p : ℕ} [Fact p.Prime] {q : ℚ} {n b : ℤ}
    {k : ℕ} (hb : ¬ (p : ℤ) ∣ b) (h : q * (b : ℚ) ^ k = n) :
    isPadicallyIntegral p q ∧ ((p : ℤ) ∣ n → vanishesModuloPrime p q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨by simp [isPadicallyIntegral], fun _ => Or.inl rfl⟩
  have hNonneg6 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hqAux5 : (b : ℚ) ≠ 0 := by exact_mod_cast hNonneg6
  have hVal2 : padicValRat p q = padicValInt p n := by
    rw [← padicValRat.of_int, ← h, padicValRat.mul hq (pow_ne_zero _ hqAux5),
      padicValRat.pow, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hb]
    simp
  refine ⟨by rw [isPadicallyIntegral, hVal2]; exact_mod_cast Nat.zero_le _, fun hn => Or.inr ?_⟩
  have hnNeZero : n ≠ 0 := by
    rintro rfl
    simp [hq, hqAux5] at h
  rw [hVal2]
  have := (padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hn)
  rcases this with h0 | h1
  · exact absurd h0 hnNeZero
  · exact_mod_cast h1

theorem not_prime_dvd_dupMap_gcd_nonsingular : NonsingularDuplicationGcdUnit := by
  intro A B _ p hp hFifth P hP a b hab ⟨t, ht⟩ hdvd
  have := Fact.mk hp
  have hU : (p : ℤ) ∣ duplicationForms A B ![a, b] 0 := hdvd.trans (Int.gcd_dvd_left _ _)
  have hV : (p : ℤ) ∣ duplicationForms A B ![a, b] 1 := hdvd.trans (Int.gcd_dvd_right _ _)
  obtain ⟨hb, hF, hG⟩ := prime_dvd_dupMap_implies_double_root hp hFifth hab hU hV
  have hPos12 := congrFun ht 0
  have htLower := congrFun ht 1
  cases P with
  | zero =>
    have hNonneg6 : (b : ℚ) = 0 := by simpa [Affine.Point.xRep] using htLower
    exact hb (by rw [show b = 0 by exact_mod_cast hNonneg6]; exact dvd_zero _)
  | some x y h =>
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, mul_one] at hPos12 htLower
    have hNonneg6 : (b : ℚ) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 by exact_mod_cast h0]; exact dvd_zero _)
    have hx : x * (b : ℚ) ^ 1 = a := by rw [hPos12, htLower]; ring
    have hy : y ^ 2 * (b : ℚ) ^ 3 = ((a ^ 3 + A * a * b ^ 2 + B * b ^ 3 : ℤ) : ℚ) := by
      have he := (Affine.equation_iff x y).mp h.1
      simp only [shortWeierstrassCurve] at he
      have hy2 : y ^ 2 = x ^ 3 + A * x + B := by linear_combination he
      rw [hy2]
      push_cast
      rw [← hx]
      ring
    have hg : (3 * x ^ 2 + A) * (b : ℚ) ^ 2 = ((3 * a ^ 2 + A * b ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [← hx]
      ring
    refine hP ⟨(rat_p_integral_and_dvd_of_mul_pow hb hx).1, ?_,
      (rat_p_integral_and_dvd_of_mul_pow hb hg).2 hG⟩
    rcases (rat_p_integral_and_dvd_of_mul_pow hb hy).2 hF with h0 | hpos
    · exact Or.inl (pow_eq_zero_iff (by norm_num) |>.mp h0)
    · refine Or.inr ?_
      rw [padicValRat.pow] at hpos
      push_cast at hpos
      omega

end ArithmeticResults

end
