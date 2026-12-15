/- Reading edition
Defines a uniform bound on integral points of y²=x³+ax+b with nonzero discriminant and gcd
dividing a power of 6, and derives it from the general integral point bound.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
public import P.Consequences.U.UniformHyperellipticReductions

@[expose] public section

namespace ArithmeticResults.UniformPowerValues

def IntegralPointBound2 (B : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
  {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

theorem integral_point_bound_of_integral {B : ℕ} (h : ArithmeticResults.Integral.rationalIntegralPointBoundWith B) :
    IntegralPointBound2 B := by
  rintro a b hΔ ⟨k, hk⟩
  refine le_trans ?_ (h a b hΔ fun p hp h5 ⟨ha, hb⟩ => ?_)
  · refine Set.encard_le_encard_of_injOn (f := fun q : ℤ × ℤ => ((q.1 : ℚ), (q.2 : ℚ))) (fun q hq => ⟨?_, ?_⟩) ?_
    · have : q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b := hq
      show (q.2 : ℚ) ^ 2 = (q.1 : ℚ) ^ 3 + a * q.1 + b
      exact_mod_cast this
    · intro p hp hd
      exact absurd (Nat.dvd_one.1 (by simpa using hd)) hp.ne_one
    · intro q _ r _ e
      simpa [Prod.ext_iff] using e
  · have h6 : p ∣ 6 := hp.dvd_of_dvd_pow
      ((Int.dvd_gcd ((dvd_pow_self _ (by norm_num)).trans ha) ((dvd_pow_self _ (by norm_num)).trans hb)).trans hk)
    have := Nat.le_of_dvd (by norm_num) h6
    interval_cases p
    · omega
    · exact absurd hp (by norm_num)

theorem IntegralPointBound2.bound {B : ℕ} (h : IntegralPointBound2 B) : IntegralPointsBound := ⟨B, h⟩

end ArithmeticResults.UniformPowerValues
