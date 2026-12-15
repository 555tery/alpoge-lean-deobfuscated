/- Reading edition
Combines separation and triple exclusion estimates with a counting bound, verifying that
the saving exponent 1/(8r(A+1)) lies in (0, 1/2].
-/

module
public import P.Arithmetic.E.ExplicitWindowCountingDefinitions

@[expose] public section

namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2

open Polynomial ArithmeticCore.PolynomialValues2

namespace ExplicitPolynomialCountBound

theorem savingExponent_natCast (r A : ℕ) : windowExponent r (A : ℝ) = 1 / ((8 * r * (A + 1) : ℕ) : ℝ) := by
  unfold windowExponent
  rw [abs_of_nonneg (Nat.cast_nonneg A)]
  push_cast
  ring

theorem savingExponent_pos {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : 0 < windowExponent r (A : ℝ) := by
  rw [savingExponent_natCast]
  have : 0 < 8 * r * (A + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) hr) (Nat.succ_pos A)
  positivity

theorem savingExponent_le_half {r : ℕ} (hr : 1 ≤ r) (A : ℕ) : windowExponent r (A : ℝ) ≤ 1 / 2 := by
  rw [savingExponent_natCast]
  have hAuxBound : 2 ≤ 8 * r * (A + 1) := by nlinarith
  have hInvPow8 : (2 : ℝ) ≤ ((8 * r * (A + 1) : ℕ) : ℝ) := by exact_mod_cast hAuxBound
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end ExplicitPolynomialCountBound

open ExplicitPolynomialCountBound in
theorem count_bound_of_triple_exclusion (hS : HeightSeparatedTranslateSeparable) (h3 : SeparatedTripleExclusion)
    (hW : CountBoundOfTripleExclusion) : ExplicitPolynomialCountBound := by
  intro f H A hsep hr hH hL X
  have hC := hW (hasLargePrimeSquareDivisor f) (windowExponent f.natDegree (A : ℝ)) (2 * H + 2) (windowThreshold f.natDegree H A)
    (savingExponent_pos hr A) (savingExponent_le_half hr A)
    (fun m s t hm hs hst ht => h3 f H A (2 * H + 2) hsep hr hH hL (hS f H hsep hH) m s t hm hs hst ht) X
  rw [savingExponent_natCast] at hC
  exact hC

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
