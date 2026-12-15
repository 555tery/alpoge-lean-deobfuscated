/- Reading edition
Studies the iteration sending a number to its integer square root times a base, proving
the logarithm halves each step and that some early iterate drops below the fourth power of
the base.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ZeroEstimates
namespace ImportedChain

theorem add_scale_le_of_bound {B d d' logSqrt hHeight4 logQ2 ex : ℝ} (hB : B ≤ d * (logSqrt + hHeight4) + ex) (hQ : 2 * logSqrt ≤ logQ2)
    (hd' : 0 ≤ d') : B + logSqrt * (2 * d' - d) ≤ d' * logQ2 + d * hHeight4 + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def sqrtStep (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem sqrtStep_zero (b q : ℕ) : sqrtStep b q 0 = q := rfl

theorem sqrtStep_succ (b q j : ℕ) : sqrtStep b q (j + 1) = Nat.sqrt (sqrtStep b q j) * b := by
  unfold sqrtStep
  rw [Function.iterate_succ_apply']

theorem one_le_sqrtStep {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ sqrtStep b q j := by
  induction j with
  | zero => simpa [sqrtStep_zero] using hq
  | succ j ih =>
    rw [sqrtStep_succ]
    have : 1 ≤ Nat.sqrt (sqrtStep b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem two_log_sqrt_le_log (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem log_sqrtStep_succ_le_half {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtStep b q (j + 1)) - 2 * Real.log b ≤ (Real.log (sqrtStep b q j) - 2 * Real.log b) / 2 := by
  rw [sqrtStep_succ]
  have hx1 : 1 ≤ sqrtStep b q j := one_le_sqrtStep hb hq j
  have hs1 : 1 ≤ Nat.sqrt (sqrtStep b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (sqrtStep b q j) := by exact_mod_cast hs1
  have hBPos : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := two_log_sqrt_le_log (sqrtStep b q j)
  push_cast
  rw [Real.log_mul hs0.ne' hBPos.ne']
  linarith

theorem log_sqrtStep_le_div_pow {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (sqrtStep b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [sqrtStep_zero]
  | succ j ih =>
    calc Real.log (sqrtStep b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (sqrtStep b q j) - 2 * Real.log b) / 2 := log_sqrtStep_succ_le_half hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem sqrtStep_lt_pow_four {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : sqrtStep b q N < b ^ 4 := by
  have hle := log_sqrtStep_le_div_pow hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (sqrtStep b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have hB4Pos : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (sqrtStep b q N) :=
    Real.log_le_log hB4Pos (by exact_mod_cast hc)
  linarith

theorem exists_first_small_iterate {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, sqrtStep b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ sqrtStep b q j := by
  classical
  have hex : ∃ i, sqrtStep b q i < b ^ 4 := ⟨N, sqrtStep_lt_pow_four hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (sqrtStep_lt_pow_four hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem pow_three_le_sqrtStep_succ {b q j : ℕ} (h : b ^ 4 ≤ sqrtStep b q j) : b ^ 3 ≤ sqrtStep b q (j + 1) := by
  rw [sqrtStep_succ]
  have : b ^ 2 ≤ Nat.sqrt (sqrtStep b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (sqrtStep b q   j) * b := Nat.mul_le_mul_right b this

end ImportedChain
end ZeroEstimates
