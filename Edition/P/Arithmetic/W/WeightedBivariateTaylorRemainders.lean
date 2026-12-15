/- Reading edition
Expands polynomials of bidegree at most (4, 3) along lines and bounds Taylor remainders
using coefficient weights 12 and 18.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion
open Finset

def evalBivariate3 (γ : ℕ → ℕ → ℝ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * u ^ i * v ^ j

def bivariateTaylorCoeff (γ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) : ℝ :=
  ∑ i ∈ range 5, ∑ j ∈ range 4,
    γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)

def HasWeightedDegreeBound (γ : ℕ → ℕ → ℝ) (W : ℕ) : Prop := ∀ i j, γ i j ≠ 0 → 12 * i + 18 * j ≤ W

def weightedAbsCoeffSum (γ : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range 5, ∑ j ∈ range 4, |γ i j| * 2 ^ i * 2 ^ j

def truncatedRayTaylorSum (γ : ℕ → ℕ → ℝ) (N : ℕ) (u v m t : ℝ) : ℝ :=
  ∑ k ∈ range 5, ∑ l ∈ range 4, if k + l < N then bivariateTaylorCoeff γ k l u v * m ^ l * t ^ (k + l) else 0

theorem taylor_coeff_zero_zero (γ : ℕ → ℕ → ℝ) (u v : ℝ) :
    bivariateTaylorCoeff γ 0 0 u v = evalBivariate3 γ u v := by
  simp [bivariateTaylorCoeff, evalBivariate3]

theorem add_pow_eq_sum_extended_range {i n : ℕ} (hi : i < n) (x y : ℝ) :
    (x + y) ^ i = ∑ k ∈ range n, (i.choose k : ℝ) * x ^ (i - k) * y ^ k := by
  rw [add_comm, add_pow]
  have hsub : range (i + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub]
  · exact sum_congr rfl fun k _ => by ring
  · intro k _ hk
    rw [mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem eval_bivariate_add_eq_taylor_sum (γ : ℕ → ℕ → ℝ) (u v a b : ℝ) :
    evalBivariate3 γ (u + a) (v + b) =
      ∑ k ∈ range 5, ∑ l ∈ range 4, bivariateTaylorCoeff γ k l u v * a ^ k * b ^ l := by
  unfold evalBivariate3 bivariateTaylorCoeff
  calc ∑ i ∈ range 5, ∑ j ∈ range 4, γ i j * (u + a) ^ i * (v + b) ^ j
      = ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ k ∈ range 5, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := by
        refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
        rw [add_pow_eq_sum_extended_range (mem_range.1 hi), add_pow_eq_sum_extended_range (mem_range.1 hj), mul_assoc,
          sum_mul_sum, mul_sum]
        exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = ∑ i ∈ range 5, ∑ k ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ j ∈ range 4, ∑ l ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_comm
    _ = ∑ k ∈ range 5, ∑ i ∈ range 5, ∑ l ∈ range 4, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range 5, ∑ l ∈ range 4, ∑ i ∈ range 5, ∑ j ∈ range 4,
          γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l) *
            a ^ k * b ^ l := sum_congr rfl fun k _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
        rw [sum_mul, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul, sum_mul]

theorem taylor_coeff_eq_zero_of_weight_lt {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : HasWeightedDegreeBound γ W) {k l : ℕ}
    (hCeil : W < 12 * k + 18 * l) (u v : ℝ) : bivariateTaylorCoeff γ k l u v = 0 := by
  unfold bivariateTaylorCoeff
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simp [Nat.choose_eq_zero_of_lt hk]
  by_cases hl : j < l
  · simp [Nat.choose_eq_zero_of_lt hl]
  omega

theorem weighted_coeff_sum_nonneg (γ : ℕ → ℕ → ℝ) : 0 ≤ weightedAbsCoeffSum γ := by
  unfold weightedAbsCoeffSum
  positivity

theorem abs_taylor_summand_le_of_weight_bound {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : HasWeightedDegreeBound γ W) {i j : ℕ} (hi : i < 5)
    (hj : j < 4) (k l : ℕ) {K s u v : ℝ} (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (hWitness : |v| ≤ K * s ^ 18) :
    |γ i j * (i.choose k : ℝ) * (j.choose l : ℝ) * u ^ (i - k) * v ^ (j - l)| ≤
      |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hR : 0 ≤ |γ i j| * 2 ^ i * 2 ^ j * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by positivity
  by_cases hγ : γ i j = 0
  · simp [hγ]
  have hw := h i j hγ
  by_cases hk : i < k
  · simpa [Nat.choose_eq_zero_of_lt hk] using hR
  by_cases hl : j < l
  · simpa [Nat.choose_eq_zero_of_lt hl] using hR
  have hc1 : (i.choose k : ℝ) ≤ 2 ^ i := by exact_mod_cast Nat.choose_le_two_pow i k
  have hcBound3 : (j.choose l : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j l
  have hu' : |u| ^ (i - k) ≤ (K * s ^ 12) ^ (i - k) := pow_le_pow_left₀ (abs_nonneg _) hu _
  have hv' : |v| ^ (j - l) ≤ (K * s ^ 18) ^ (j - l) := pow_le_pow_left₀ (abs_nonneg _) hWitness _
  have hHeightPos3 : K ^ (i - k + (j - l)) ≤ K ^ 7 := pow_le_pow_right₀ hK (by omega)
  have hse : s ^ (12 * (i - k) + 18 * (j - l)) ≤ s ^ (W - 12 * k - 18 * l) :=
    pow_le_pow_right₀ hs (by omega)
  have hProduct3 : (K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l) =
      K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
    ring
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast]
  calc |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * |u| ^ (i - k) * |v| ^ (j - l)
      = |γ i j| * (i.choose k : ℝ) * (j.choose l : ℝ) * (|u| ^ (i - k) * |v| ^ (j - l)) := by
        ring
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * ((K * s ^ 12) ^ (i - k) * (K * s ^ 18) ^ (j - l)) := by
        gcongr
    _ = |γ i j| * 2 ^ i * 2 ^ j * (K ^ (i - k + (j - l)) * s ^ (12 * (i - k) + 18 * (j - l))) := by
        rw [hProduct3]
    _ ≤ |γ i j| * 2 ^ i * 2 ^ j * (K ^ 7 * s ^ (W - 12 * k - 18 * l)) := by
        gcongr
    _ = _ := by ring

theorem abs_taylor_coeff_le {γ : ℕ → ℕ → ℝ} {W : ℕ} (h : HasWeightedDegreeBound γ W) (k l : ℕ) {K s u v : ℝ}
    (hK : 1 ≤ K) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12) (hWitness : |v| ≤ K * s ^ 18) :
    |bivariateTaylorCoeff γ k l u v| ≤ weightedAbsCoeffSum γ * K ^ 7 * s ^ (W - 12 * k - 18 * l) := by
  unfold bivariateTaylorCoeff weightedAbsCoeffSum
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  exact abs_taylor_summand_le_of_weight_bound h (mem_range.1 hi) (mem_range.1 hj) k l hK hs hu hWitness

theorem abs_line_taylor_term_remainder_le {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : HasWeightedDegreeBound γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (hWitness : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) {k l : ℕ} (hl : l < 4) :
    |bivariateTaylorCoeff γ k l u v * t ^ k * (m * t) ^ l -
        (if k + l < N then bivariateTaylorCoeff γ k l u v * m ^ l * t ^ (k + l) else 0)| ≤
      weightedAbsCoeffSum γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  have hs0 : 0 ≤ s := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hLBound : 0 ≤ L := by linarith
  have hB := weighted_coeff_sum_nonneg γ
  have hR : 0 ≤ weightedAbsCoeffSum γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by positivity
  by_cases hCeil : k + l < N
  · simp only [hCeil, ↓reduceIte]
    have hz : bivariateTaylorCoeff γ k l u v * t ^ k * (m * t) ^ l -
        bivariateTaylorCoeff γ k l u v * m ^ l * t ^ (k + l) = 0 := by ring
    rw [hz, abs_zero]
    exact hR
  simp only [hCeil, ↓reduceIte, sub_zero]
  by_cases hw : W < 12 * k + 18 * l
  · rw [taylor_coeff_eq_zero_of_weight_lt h hw, zero_mul, zero_mul, abs_zero]
    exact hR
  have hT := abs_taylor_coeff_le h k l hK hs hu hWitness
  have hm' : |m| ^ l ≤ L ^ 3 * s ^ (6 * l) := by
    calc |m| ^ l ≤ (L * s ^ 6) ^ l := pow_le_pow_left₀ (abs_nonneg _) hm _
      _ = L ^ l * s ^ (6 * l) := by rw [mul_pow, ← pow_mul]
      _ ≤ L ^ 3 * s ^ (6 * l) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) (by positivity)
  have ht' : |t| ^ (k + l - N) ≤ (s ^ 12) ^ (k + l - N) := pow_le_pow_left₀ (abs_nonneg _) ht _
  have hExp : W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N) = W - 12 * N := by omega
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_mul]
  calc |bivariateTaylorCoeff γ k l u v| * |t| ^ k * (|m| * |t|) ^ l
      = |bivariateTaylorCoeff γ k l u v| * |m| ^ l * (|t| ^ N * |t| ^ (k + l - N)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : N ≤ k + l), mul_pow, pow_add]
        ring
    _ ≤ (weightedAbsCoeffSum γ * K ^ 7 * s ^ (W - 12 * k - 18 * l)) * (L ^ 3 * s ^ (6 * l)) *
          (|t| ^ N * (s ^ 12) ^ (k + l - N)) := by
        gcongr
    _ = weightedAbsCoeffSum γ * K ^ 7 * L ^ 3 * |t| ^ N *
          s ^ (W - 12 * k - 18 * l + 6 * l + 12 * (k + l - N)) := by
        rw [← pow_mul, pow_add, pow_add]
        ring
    _ = _ := by rw [hExp]

theorem abs_line_taylor_remainder_le {γ : ℕ → ℕ → ℝ} {W N : ℕ} (h : HasWeightedDegreeBound γ W) (hN : 12 * N ≤ W)
    {K L s u v m t : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hs : 1 ≤ s) (hu : |u| ≤ K * s ^ 12)
    (hWitness : |v| ≤ K * s ^ 18) (hm : |m| ≤ L * s ^ 6) (ht : |t| ≤ s ^ 12) :
    |evalBivariate3 γ (u + t) (v + m * t) - truncatedRayTaylorSum γ N u v m t| ≤
      20 * weightedAbsCoeffSum γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) := by
  rw [eval_bivariate_add_eq_taylor_sum]
  unfold truncatedRayTaylorSum
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc |∑ k ∈ range 5, ∑ l ∈ range 4, (bivariateTaylorCoeff γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then bivariateTaylorCoeff γ k l u v * m ^ l * t ^ (k + l) else 0)|
      ≤ ∑ k ∈ range 5, ∑ l ∈ range 4, |bivariateTaylorCoeff γ k l u v * t ^ k * (m * t) ^ l -
          if k + l < N then bivariateTaylorCoeff γ k l u v * m ^ l * t ^ (k + l) else 0| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ k ∈ range 5, ∑ l ∈ range 4,
          weightedAbsCoeffSum γ * K ^ 7 * L ^ 3 * |t| ^ N * s ^ (W - 12 * N) :=
        sum_le_sum fun k _ => sum_le_sum fun l hl =>
          abs_line_taylor_term_remainder_le h hN hK hL hs hu hWitness hm ht (mem_range.1 hl)
    _ = _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

theorem line_taylor_truncation_one (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncatedRayTaylorSum γ 1 u v m t = evalBivariate3 γ u v := by
  simp [truncatedRayTaylorSum, sum_range_succ, taylor_coeff_zero_zero]

theorem line_taylor_truncation_two (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncatedRayTaylorSum γ 2 u v m t =
      evalBivariate3 γ u v + (bivariateTaylorCoeff γ 1 0 u v + bivariateTaylorCoeff γ 0 1 u v * m) * t := by
  simp [truncatedRayTaylorSum, sum_range_succ, taylor_coeff_zero_zero]
  ring

theorem line_taylor_truncation_three (γ : ℕ → ℕ → ℝ) (u v m t : ℝ) :
    truncatedRayTaylorSum γ 3 u v m t =
      evalBivariate3 γ u v + (bivariateTaylorCoeff γ 1 0 u v + bivariateTaylorCoeff γ 0 1 u v * m) * t +
        (bivariateTaylorCoeff γ 2 0 u v + bivariateTaylorCoeff γ 1 1 u v * m + bivariateTaylorCoeff γ 0 2 u v * m ^ 2) *
          t ^ 2 := by
  simp [truncatedRayTaylorSum, sum_range_succ, taylor_coeff_zero_zero]
  ring

theorem eval_bivariate_add (γ δ : ℕ → ℕ → ℝ) (u v : ℝ) :
    evalBivariate3 (γ + δ) u v = evalBivariate3 γ u v + evalBivariate3 δ u v := by
  simp only [evalBivariate3, Pi.add_apply, add_mul, sum_add_distrib]

theorem taylor_coeff_add (γ δ : ℕ → ℕ → ℝ) (k l : ℕ) (u v : ℝ) :
    bivariateTaylorCoeff (γ + δ) k l u v = bivariateTaylorCoeff γ k l u v + bivariateTaylorCoeff δ k l u v := by
  simp only [bivariateTaylorCoeff, Pi.add_apply, add_mul, sum_add_distrib]

theorem HasWeightedDegreeBound.add {γ δ : ℕ → ℕ → ℝ} {W : ℕ} (hγ : HasWeightedDegreeBound γ W) (hδ : HasWeightedDegreeBound δ W) :
    HasWeightedDegreeBound (γ + δ) W := by
  intro i j hij
  by_cases h0 : γ i j = 0
  · refine hδ i j fun hd => hij ?_
    simp [h0, hd]
  · exact hγ i j h0

theorem HasWeightedDegreeBound.mono {γ : ℕ → ℕ → ℝ} {W W' : ℕ} (h : HasWeightedDegreeBound γ W) (hW : W ≤ W') :
    HasWeightedDegreeBound γ W' :=
  fun i j hij => (h i j hij).trans hW

end ArithmeticCore.Deduction2.BinaryValues2.CuspThreePointExclusion
