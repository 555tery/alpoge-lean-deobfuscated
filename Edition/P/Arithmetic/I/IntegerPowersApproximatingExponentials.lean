/- Reading edition
Combines two integer approximation estimates that bound a target by nearby even powers and
place an exponential between powers of a common integer.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

open Real

private theorem exists_integer_power_approximation : integerPowerUpperApproximation := by
  intro k lam δ J hk hδ hIndexJ hLamBound
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have hLamNonneg : 0 < lam := (exp_pos _).trans_le hLamBound
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) hLamNonneg]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le hIndexJ).trans hL) hk'.le)
  have hPowEq9 : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log hLamNonneg]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hqLower : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have hLogQBound : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast hqLower, ?_, ?_, hLogQBound, fun C₀ hC₀ => ?_⟩
  · rw [← hPowEq9]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, hPowEq9, pow_mul]; norm_num
  · have hqPos2 : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le hqLower
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA hLogQBound (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log hqPos2]

private theorem exists_integer_powers_bracketing_exp : exponentialPowerSandwich := by
  intro k δ J hk hIndexJ
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have hNormSq : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have hFPow2 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have hLeFloor : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have hTransfer7 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast hNormSq.trans hLeFloor, hLeFloor, ?_, ?_⟩
  · rw [← hFPow2, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) hTransfer7 _
  · rw [← hFPow2]
    exact pow_le_pow_left₀ (by positivity) hLeFloor _

theorem integer_power_approximation_pair : integerPowerApproximationBounds := ⟨exists_integer_power_approximation, exists_integer_powers_bracketing_exp⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
