/- Reading edition
Establishes arithmetic inequalities for truncated weighted coefficient sums and bounds
coefficients of powers of a series and its inverse when the series stays close to one.
-/

import Mathlib

noncomputable section

open PowerSeries Finset

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.TruncatedWeightedSeminorm

variable {R : Type} [CommRing R] (ν : RingSeminorm R) {r : ℝ}

def weightedCoeffSum (r : ℝ) (N : ℕ) (q : PowerSeries R) : ℝ :=
  ∑ k ∈ range (N + 1), ν (coeff k q) * r ^ k

private theorem seminorm_sum_le {ι : Type} (s : Finset ι) (f : ι → R) : ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (map_add_le_add ν _ _).trans (add_le_add le_rfl ih)

theorem evaluate_weights_nonneg (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) : 0 ≤ weightedCoeffSum ν r N q :=
  sum_nonneg fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem weighted_coeff_le_evaluate_weights (hr : 0 ≤ r) {N k : ℕ} (hk : k ≤ N) (q : PowerSeries R) :
    ν (coeff k q) * r ^ k ≤ weightedCoeffSum ν r N q :=
  single_le_sum (f := fun k => ν (coeff k q) * r ^ k) (fun k _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k))
    (mem_range.mpr (by omega))

theorem evaluate_weights_mono (hr : 0 ≤ r) {N N' : ℕ} (h : N ≤ N') (q : PowerSeries R) :
    weightedCoeffSum ν r N q ≤ weightedCoeffSum ν r N' q :=
  sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
    fun k _ _ => mul_nonneg (apply_nonneg ν _) (pow_nonneg hr k)

theorem evaluate_weights_add_le (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    weightedCoeffSum ν r N (p + q) ≤ weightedCoeffSum ν r N p + weightedCoeffSum ν r N q := by
  unfold weightedCoeffSum
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add ν _ _) (pow_nonneg hr k)

theorem evaluate_weights_neg (N : ℕ) (q : PowerSeries R) : weightedCoeffSum ν r N (-q) = weightedCoeffSum ν r N q := by
  unfold weightedCoeffSum
  simp only [map_neg, map_neg_eq_map]

theorem evaluate_weights_sub_le (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    weightedCoeffSum ν r N (p - q) ≤ weightedCoeffSum ν r N p + weightedCoeffSum ν r N q := by
  rw [sub_eq_add_neg, ← evaluate_weights_neg ν (q := q)]
  exact evaluate_weights_add_le ν hr N p (-q)

theorem evaluate_weights_C_mul_le (hr : 0 ≤ r) (N : ℕ) (c : R) (q : PowerSeries R) :
    weightedCoeffSum ν r N (C c * q) ≤ ν c * weightedCoeffSum ν r N q := by
  unfold weightedCoeffSum
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [coeff_C_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (pow_nonneg hr k)

theorem evaluate_weights_sum_le (hr : 0 ≤ r) (N : ℕ) {ι : Type} (s : Finset ι) (p : ι → PowerSeries R) :
    weightedCoeffSum ν r N (∑ i ∈ s, p i) ≤ ∑ i ∈ s, weightedCoeffSum ν r N (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedCoeffSum]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (evaluate_weights_add_le ν hr N _ _).trans (add_le_add le_rfl ih)

theorem evaluate_weights_one_le (hν : ν 1 ≤ 1) (N : ℕ) : weightedCoeffSum ν r N 1 ≤ 1 := by
  unfold weightedCoeffSum
  rw [sum_range_succ']
  simp only [coeff_one, pow_zero, mul_one, ite_true]
  rw [sum_eq_zero fun k _ => by simp]
  simpa using hν

theorem evaluate_weights_succ_X_mul (N : ℕ) (q : PowerSeries R) :
    weightedCoeffSum ν r (N + 1) (X * q) = r * weightedCoeffSum ν r N q := by
  unfold weightedCoeffSum
  rw [sum_range_succ', mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, zero_mul, add_zero, pow_succ]
  exact sum_congr rfl fun k _ => by ring

private theorem evaluate_weights_zero_X_mul (q : PowerSeries R) : weightedCoeffSum ν r 0 (X * q) = 0 := by
  simp [weightedCoeffSum, coeff_zero_X_mul]

theorem evaluate_weights_X_mul_le (hr : 0 ≤ r) (N : ℕ) (q : PowerSeries R) :
    weightedCoeffSum ν r N (X * q) ≤ r * weightedCoeffSum ν r N q := by
  cases N with
  | zero => rw [evaluate_weights_zero_X_mul]; exact mul_nonneg hr (evaluate_weights_nonneg ν hr _ _)
  | succ N =>
    rw [evaluate_weights_succ_X_mul]
    exact mul_le_mul_of_nonneg_left (evaluate_weights_mono ν hr (by omega) q) hr

theorem evaluate_weights_X_pow_mul_le (hr : 0 ≤ r) (N j : ℕ) (q : PowerSeries R) :
    weightedCoeffSum ν r N (X ^ j * q) ≤ r ^ j * weightedCoeffSum ν r N q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (evaluate_weights_X_mul_le ν hr N _).trans (mul_le_mul_of_nonneg_left ih hr)

theorem evaluate_weights_succ_X_pow_mul_le (hr : 0 ≤ r) (N : ℕ) {j : ℕ} (hj : 1 ≤ j) (q : PowerSeries R) :
    weightedCoeffSum ν r (N + 1) (X ^ j * q) ≤ r ^ j * weightedCoeffSum ν r N q := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ', mul_assoc, evaluate_weights_succ_X_mul, pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (evaluate_weights_X_pow_mul_le ν hr N i q) hr

theorem evaluate_weights_mul_le (hr : 0 ≤ r) (N : ℕ) (p q : PowerSeries R) :
    weightedCoeffSum ν r N (p * q) ≤ weightedCoeffSum ν r N p * weightedCoeffSum ν r N q := by
  unfold weightedCoeffSum
  rw [sum_mul_sum]
  set g : ℕ → ℕ → ℝ := fun i j => (ν (coeff i p) * r ^ i) * (ν (coeff j q) * r ^ j) with hg
  have hg0 : ∀ i j, 0 ≤ g i j := fun i j =>
    mul_nonneg (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr i)) (mul_nonneg (apply_nonneg ν _) (pow_nonneg hr j))
  calc ∑ k ∈ range (N + 1), ν (coeff k (p * q)) * r ^ k
      ≤ ∑ k ∈ range (N + 1), ∑ i ∈ range (k + 1), g i (k - i) := by
        refine sum_le_sum fun k _ => ?_
        rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine (mul_le_mul_of_nonneg_right (seminorm_sum_le ν _ _) (pow_nonneg hr k)).trans ?_
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [hg, show r ^ k = r ^ i * r ^ (k - i) by rw [← pow_add]; congr 1; omega]
        calc ν (coeff i p * coeff (k - i) q) * (r ^ i * r ^ (k - i))
            ≤ ν (coeff i p) * ν (coeff (k - i) q) * (r ^ i * r ^ (k - i)) :=
              mul_le_mul_of_nonneg_right (map_mul_le_mul ν _ _) (mul_nonneg (pow_nonneg hr _) (pow_nonneg hr _))
          _ = ν (coeff i p) * r ^ i * (ν (coeff (k - i) q) * r ^ (k - i)) := by ring
    _ = ∑ i ∈ range (N + 1), ∑ k ∈ Ico i (N + 1), g i (k - i) := by
        simp only [range_eq_Ico]
        exact (sum_Ico_Ico_comm 0 (N + 1) fun i k => g i (k - i)).symm
    _ ≤ ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), g i j := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_left]
        exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (by have := mem_range.mp hx; omega))
          fun j _ _ => hg0 i j

theorem evaluate_weights_mul_succ_of_zero (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} (hp : constantCoeff p = 0)
    (q : PowerSeries R) :
    weightedCoeffSum ν r (N + 1) (p * q) ≤ weightedCoeffSum ν r (N + 1) p * weightedCoeffSum ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  rw [mul_assoc, evaluate_weights_succ_X_mul, evaluate_weights_succ_X_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (evaluate_weights_mul_le ν hr N p' q) hr

theorem evaluate_weights_pow_le (hν : ν 1 ≤ 1) (hr : 0 ≤ r) (N n : ℕ) (p : PowerSeries R) :
    weightedCoeffSum ν r N (p ^ n) ≤ weightedCoeffSum ν r N p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact evaluate_weights_one_le ν hν N
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (evaluate_weights_mul_le ν hr N _ _).trans (mul_le_mul_of_nonneg_right ih (evaluate_weights_nonneg ν hr N p))

theorem evaluate_weights_congr {N : ℕ} {p q : PowerSeries R} (h : ∀ k ≤ N, coeff k p = coeff k q) :
    weightedCoeffSum ν r N p = weightedCoeffSum ν r N q :=
  sum_congr rfl fun k hk => by rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private theorem evaluate_weights_inverse_le_two (hν : ν 1 ≤ 1) (hr : 0 ≤ r) {W V : PowerSeries R} (hWV : W * V = 1)
    (hAux6 : constantCoeff W = 1) (hW : ∀ N, weightedCoeffSum ν r N (W - 1) ≤ 1 / 2) (N : ℕ) :
    weightedCoeffSum ν r N V ≤ 2 := by
  have hV : V = 1 - (W - 1) * V := by rw [sub_mul, hWV, one_mul]; ring
  have h0 : constantCoeff (W - 1) = 0 := by simp [hAux6]
  induction N with
  | zero =>
    have hc : coeff 0 V = 1 := by
      have := congrArg constantCoeff hWV
      rw [map_mul, hAux6, one_mul, map_one] at this
      simpa using this
    simp only [weightedCoeffSum, zero_add, range_one, sum_singleton, hc, pow_zero, mul_one]
    linarith
  | succ N ih =>
    rw [hV]
    calc weightedCoeffSum ν r (N + 1) (1 - (W - 1) * V)
        ≤ weightedCoeffSum ν r (N + 1) 1 + weightedCoeffSum ν r (N + 1) ((W - 1) * V) := evaluate_weights_sub_le ν hr _ _ _
      _ ≤ 1 + 1 / 2 * 2 := by
        refine add_le_add (evaluate_weights_one_le ν hν _) ?_
        refine (evaluate_weights_mul_succ_of_zero ν hr N h0 V).trans ?_
        exact mul_le_mul (hW _) ih (evaluate_weights_nonneg ν hr _ _) (by norm_num)
      _ = 2 := by norm_num

theorem coeff_pow_and_inverse_pow_bound (hν : ν 1 ≤ 1) (hr : 0 < r) {W V : PowerSeries R} (hWV : W * V = 1)
    (hAux6 : constantCoeff W = 1) (hW : ∀ N, weightedCoeffSum ν r N (W - 1) ≤ 1 / 2) (j n : ℕ) :
    ν (coeff n (W ^ j)) ≤ 2 ^ j / r ^ n ∧ ν (coeff n (V ^ j)) ≤ 2 ^ j / r ^ n := by
  have hrn : 0 < r ^ n := pow_pos hr n
  have key : ∀ q : PowerSeries R, weightedCoeffSum ν r n q ≤ 2 → ν (coeff n (q ^ j)) ≤ 2 ^ j / r ^ n := by
    intro q hq
    rw [le_div_iff₀ hrn]
    refine (weighted_coeff_le_evaluate_weights ν hr.le le_rfl _).trans ?_
    exact (evaluate_weights_pow_le ν hν hr.le n j q).trans
      (pow_le_pow_left₀ (evaluate_weights_nonneg ν hr.le n q) hq j)
  refine ⟨key W ?_, key V (evaluate_weights_inverse_le_two ν hν hr.le hWV hAux6 hW n)⟩
  calc weightedCoeffSum ν r n W = weightedCoeffSum ν r n (1 + (W - 1)) := by rw [add_sub_cancel]
    _ ≤ weightedCoeffSum ν r n 1 + weightedCoeffSum ν r n (W - 1) := evaluate_weights_add_le  ν hr.le _ _ _
    _ ≤ 1 + 1 / 2 := add_le_add (evaluate_weights_one_le ν hν n) (hW n)
    _ ≤ 2 := by norm_num

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator.TruncatedWeightedSeminorm
