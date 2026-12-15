/- Reading edition
Expresses finite-place valuations of rational numbers through q-adic orders and uses
coefficient order bounds to control polynomial evaluations at bounded points.
-/

module
public import P.Arithmetic.G.GaloisOrbitInterpolationStatements

@[expose] public section

open scoped BigOperators

namespace ArithmeticCore.UniformSelection.Loc

open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core

variable {L : Type} [Field L] [NumberField L]

private theorem valuation_natCast_eq_one_of_coprime {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {m : ℕ}
    (hm : Nat.Coprime q m) : w.valuation L (m : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hm
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : (x : 𝓞 L) * (q : 𝓞 L) + (y : 𝓞 L) * (m : 𝓞 L) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hxy
    push_cast at this
    exact this
  rw [← h1]
  exact add_mem (Ideal.mul_mem_left _ _ hq.2) (Ideal.mul_mem_left _ _ hmem)

theorem valuation_nat_cast_eq_pow_padic_val {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {m : ℕ} (hm : m ≠ 0) :
    w.valuation L (m : L) = w.valuation L (q : L) ^ padicValNat q m := by
  rw [← Nat.factorization_def m hq.1]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m q]
  rw [Nat.cast_mul, map_mul, Nat.cast_pow, map_pow,
    valuation_natCast_eq_one_of_coprime hq (Nat.coprime_ordCompl hq.1 hm), mul_one]

theorem valuation_int_cast_eq_pow_padic_val {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {z : ℤ} (hz : z ≠ 0) :
    w.valuation L (z : L) = w.valuation L (q : L) ^ padicValNat q z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using valuation_nat_cast_eq_pow_padic_val hq (m := n) (by omega)
  · simpa [Valuation.map_neg] using valuation_nat_cast_eq_pow_padic_val hq (m := n) (by omega)

theorem valuation_rat_cast_eq_zpow_padic_val {w : pairConsistencyIndicator L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    w.valuation L (r : L) = w.valuation L (q : L) ^ padicValRat q r := by
  have hqPos2 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  rw [Rat.cast_def, map_div₀, valuation_int_cast_eq_pow_padic_val hq (Rat.num_ne_zero.2 hr),
      valuation_nat_cast_eq_pow_padic_val hq r.den_nz,
    ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hqPos2]
  rfl

theorem eval_bound_of_coeff_padicVal : coeffValuationImpliesEvalBound := by
  intro L _ _ ι _ Φ w q B N a hq hB hdeg hcoeff i
  have hPos12 : w.valuation L (q : L) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have htLower : w.valuation L (q : L) ≤ 1 := by
    simpa using w.valuation_le_one (K := L) (q : 𝓞 L)
  have anti : ∀ {m n : ℤ}, m ≤ n → w.valuation L (q : L) ^ n ≤ w.valuation L (q : L) ^ m :=
    fun h => zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hPos12) htLower h
  have hρ : w.valuation L (Φ.ρ i) ≤ w.valuation L (q : L) ^ (-(B : ℤ)) := by
    have := hB.1 i
    unfold ValuationAtMostPow at this
    rwa [map_zpow₀] at this
  unfold ValuationAtMostPow
  rw [map_zpow₀, aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => ?_
  by_cases hk : a.coeff k = 0
  · simp [hk]
  · have hFactorBound : k < Fintype.card ι := by
      have := (le_degree_of_ne_zero hk).trans_lt hdeg
      exact_mod_cast this
    have hkz : (k : ℤ) ≤ Fintype.card ι := by exact_mod_cast hFactorBound.le
    have hB0 : (0 : ℤ) ≤ B := Nat.cast_nonneg B
    rw [Rat.smul_def, map_mul, map_pow, valuation_rat_cast_eq_zpow_padic_val hq hk]
    calc w.valuation L (q : L) ^ padicValRat q (a.coeff k) * w.valuation L (Φ.ρ i) ^ k
        ≤ w.valuation L (q : L) ^ (N + Fintype.card ι * B) *
            (w.valuation L (q : L) ^ (-(B : ℤ))) ^ k :=
          mul_le_mul' (anti (hcoeff k hk)) (pow_le_pow_left' hρ k)
      _ = w.valuation L (q : L) ^ (N + Fintype.card ι * B + -(B : ℤ) * k) := by
          rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hPos12]
      _ ≤ w.valuation L (q : L) ^ N := anti (by nlinarith)

end ArithmeticCore.UniformSelection.Loc
