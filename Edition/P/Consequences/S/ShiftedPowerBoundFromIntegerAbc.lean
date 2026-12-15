/- Reading edition
Derives the shifted power bound from integer abc by removing a common divisor and
estimating radicals of products, divisors and powers.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem integer_radical_mul_le (h : NaturalRadicalProperties) (x y : ℤ) :
    integerRadical (x * y) ≤ integerRadical x * integerRadical y := by
  unfold integerRadical
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem integer_radical_le_of_dvd (h : NaturalRadicalProperties) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    integerRadical x ≤ integerRadical y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem integer_radical_le_nat_abs (h : NaturalRadicalProperties) {x : ℤ} (hx : x ≠ 0) : integerRadical x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem integer_radical_nat_pow_le (h : NaturalRadicalProperties) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    integerRadical ((a : ℤ) ^ n) ≤ a := by
  unfold integerRadical
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem int_div_dvd_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem shifted_power_bound_of_integer_abc : ShiftedPowerBoundOfIntegerAbc := by
  intro hMemRadical ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have hPowBound8 : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) hPowBound8 hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have hSign5 : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have hGcdLe : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * integerRadical ((a : ℤ) ^ n + b) := by
    refine (integer_radical_mul_le hMemRadical _ _).trans (Nat.mul_le_mul ((integer_radical_mul_le hMemRadical _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (integer_radical_le_of_dvd hMemRadical (int_div_dvd_of_dvd hga) hPowBound8).trans
        (integer_radical_nat_pow_le hMemRadical (by omega) n)
    · refine (integer_radical_le_nat_abs hMemRadical ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (int_div_dvd_of_dvd hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (integer_radical_le_of_dvd hMemRadical (int_div_dvd_of_dvd hSign5) hc).trans_eq ?_
      simp only [integerRadical, c, Int.natAbs_neg]
  have hbAux2 : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← hbAux2]; exact_mod_cast hGcdLe
  have hR' : (integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * integerRadical ((a : ℤ) ^ n + b) := by
    rw [← hbAux2]; exact_mod_cast hR
  have hKPos : 0 < K := by
    by_contra hK0
    have : K * g * (integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end ArithmeticResults
