/- Reading edition
Proves a coprime Dirichlet approximation and deduces that multiples of a real number hit
every short interval modulo one within any window of q consecutive indices.
-/

import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.LinearCombination

namespace ArithmeticCore.Roth2.Positivity2

theorem dirichlet_coprime_approximation (ξ : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ Int.gcd p q = 1 ∧ |(q : ℝ) * ξ - p| ≤ 1 / (Q + 1) := by
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hQ
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  refine ⟨r.num, r.den, r.den_pos, hden, ?_, ?_⟩
  · simpa [Int.gcd] using r.reduced
  · have hr' : (r : ℝ) = r.num / r.den := Rat.cast_def r
    have h1 : (r.den : ℝ) * ξ - r.num = r.den * (ξ - r) := by
      rw [hr']; field_simp
    rw [h1, abs_mul, abs_of_pos hq]
    calc (r.den : ℝ) * |ξ - r| ≤ r.den * (1 / ((Q + 1) * r.den)) :=
          mul_le_mul_of_nonneg_left hr hq.le
      _ = 1 / (Q + 1) := by field_simp

theorem exists_shift_in_short_interval {q : ℕ} (hq : 0 < q) (x c δ : ℝ) :
    ∃ i : ℤ, ∀ s : ℝ, 0 ≤ s → s * |δ| < 1 / q →
      c < x + i / q + s * δ ∧ x + i / q + s * δ < c + 2 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases le_or_gt 0 δ with hδ | hδ
  · refine ⟨⌊(c - x) * q⌋ + 1, fun s hs hsδ => ?_⟩
    rw [abs_of_nonneg hδ] at hsδ
    have h1 := Int.lt_floor_add_one ((c - x) * q)
    have h2 := Int.floor_le ((c - x) * q)
    have h3 : 0 ≤ s * δ := mul_nonneg hs hδ
    push_cast
    have e1 : c - x < ((⌊(c - x) * q⌋ : ℝ) + 1) / q := by rw [lt_div_iff₀ hq']; linarith
    have e2 : ((⌊(c - x) * q⌋ : ℝ) + 1) / q ≤ c - x + 1 / q := by
      rw [div_le_iff₀ hq', add_mul, one_div_mul_cancel hq'.ne']; linarith
    have hTwoBound3 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    constructor <;> linarith
  · refine ⟨⌈(c - x) * q⌉ + 1, fun s hs hsδ => ?_⟩
    rw [abs_of_neg hδ] at hsδ
    have h1 := Int.ceil_lt_add_one ((c - x) * q)
    have h2 := Int.le_ceil ((c - x) * q)
    have h3 : s * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs hδ.le
    have h4 : -(1 / q) < s * δ := by nlinarith
    push_cast
    have e1 : c - x + 1 / q ≤ ((⌈(c - x) * q⌉ : ℝ) + 1) / q := by
      rw [le_div_iff₀ hq', add_mul, one_div_mul_cancel hq'.ne']; linarith
    have e2 : ((⌈(c - x) * q⌉ : ℝ) + 1) / q < c - x + 2 / q := by
      rw [div_lt_iff₀ hq', add_mul, div_mul_cancel₀ _ hq'.ne']; linarith
    have hTwoBound3 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    constructor <;> linarith

theorem exists_index_frac_in_interval {ξ : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q) (hpq : Int.gcd p q = 1)
    (hξ : |(q : ℝ) * ξ - p| < 1 / q) (n : ℕ) (c : ℝ) :
    ∃ m : ℕ, n ≤ m ∧ m < n + q ∧ ∃ z : ℤ, c < m * ξ - z ∧ m * ξ - z < c + 2 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  set δ : ℝ := q * ξ - p with hDeltaDef
  obtain ⟨i, hi⟩ := exists_shift_in_short_interval hq (n * ξ) c δ
  have hBezout : (1 : ℤ) = p * Int.gcdA p q + q * Int.gcdB p q := by
    rw [← Int.gcd_eq_gcd_ab, hpq]; rfl
  set w : ℤ := i * Int.gcdA p q with hw
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hj0 : 0 ≤ w % q := Int.emod_nonneg _ hqz.ne'
  have hjValLeOne : w % q < q := Int.emod_lt_of_pos _ hqz
  set j : ℕ := (w % q).toNat with hj
  have hzAux3 : (j : ℤ) = w % q := Int.toNat_of_nonneg hj0
  have hjLt : j < q := by omega
  set t : ℤ := -(i * Int.gcdB p q + (w / q) * p) with ht
  have hJLe6 : (j : ℤ) * p = i + q * t := by
    rw [hzAux3, Int.emod_def, ht, hw]
    have := congrArg (fun y => i * y) hBezout
    simp only [mul_one] at this
    linear_combination -this
  have hjpReal : (j : ℝ) * p = i + q * t := by exact_mod_cast hJLe6
  refine ⟨n + j, by omega, by omega, t, ?_⟩
  have hs : (j : ℝ) / q * |δ| < 1 / q := by
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hq']
    have hjSuccLeReal : (j : ℝ) + 1 ≤ q := by exact_mod_cast hjLt
    have hDeltaNonneg := abs_nonneg δ
    calc (j : ℝ) * |δ| ≤ (q - 1) * |δ| := by
          apply mul_le_mul_of_nonneg_right _ hDeltaNonneg; linarith
      _ ≤ q * |δ| := by nlinarith
      _ < q * (1 / q) := mul_lt_mul_of_pos_left hξ hq'
      _ = 1 := by field_simp
  obtain ⟨h1, h2⟩ := hi ((j : ℝ) / q) (by positivity) hs
  have key : ((n + j : ℕ) : ℝ) * ξ - t = n * ξ + i / q + (j : ℝ) / q * δ := by
    rw [hDeltaDef]
    have : (j : ℝ) * ξ = (i + q * t) / q + (j : ℝ) / q * (q * ξ - p) := by
      rw [← hjpReal]; field_simp; ring
    push_cast
    rw [add_mul, this]; field_simp; ring
  rw [key]
  exact ⟨h1, h2⟩

end ArithmeticCore.Roth2.Positivity2
