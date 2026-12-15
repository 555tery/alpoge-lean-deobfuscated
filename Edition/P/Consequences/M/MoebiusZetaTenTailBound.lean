/- Reading edition
Proves the partial sums of μ(d)/d¹⁰ up to M approximate 1/ζ(10) within 1/M⁹, via the
Dirichlet series identity ζ·(1/ζ) = 1 and a telescoping tail estimate.
-/

module

public import P.Consequences.D.DiscriminantLatticeCountReductions
import Mathlib.NumberTheory.LSeries.Dirichlet

public section

namespace ArithmeticResults.DiscriminantCounting

open ArithmeticFunction

private noncomputable def moebiusTerm (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) ^ 10

private lemma lseries_one_ten_eq_tsum : LSeries 1 10 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 10 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    simp

private lemma lseries_moebius_ten_eq_tsum :
    LSeries (fun n => (moebius n : ℂ)) 10 = ((∑' n, moebiusTerm n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [moebiusTerm]
  · rw [LSeries.term_of_ne_zero hn, moebiusTerm]
    push_cast
    simp

private lemma tsum_inv_pow_ten_eq : ∑' n : ℕ, 1 / (n : ℝ) ^ 10 = zetaTen := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num)).tsum_eq_zero_add, zetaTen]
  simp

private lemma zetaTen_mul_tsum_moebius : zetaTen * ∑' n, moebiusTerm n = 1 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [lseries_one_ten_eq_tsum, lseries_moebius_ten_eq_tsum, tsum_inv_pow_ten_eq] at h
  exact_mod_cast h


private lemma abs_moebiusTerm_le (n : ℕ) : |moebiusTerm n| ≤ 1 / (n : ℝ) ^ 10 := by
  rw [moebiusTerm, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]
  gcongr
  exact_mod_cast abs_moebius_le_one

private lemma summable_moebiusTerm : Summable moebiusTerm :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).of_norm_bounded abs_moebiusTerm_le

private lemma inv_pow_ten_le_telescope {e : ℝ} (he : 0 < e) :
    1 / (e + 1) ^ 10 ≤ 1 / e ^ 9 - 1 / (e + 1) ^ 9 := by
  have key : e ^ 9 * (e + 2) ≤ (e + 1) ^ 10 := by
    have : (e + 1) ^ 10 = e ^ 9 * (e + 2) + (8 * e ^ 9 + 45 * e ^ 8 + 120 * e ^ 7 + 210 * e ^ 6 +
        252 * e ^ 5 + 210 * e ^ 4 + 120 * e ^ 3 + 45 * e ^ 2 + 10 * e + 1) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos he 9, pow_pos (by linarith : (0 : ℝ) < e + 1) 9]

private lemma sum_tail_inv_pow_ten_le {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10
      ≤ ∑ k ∈ Finset.range N, (1 / ((M : ℝ) + k) ^ 9 - 1 / ((M : ℝ) + (k + 1 : ℕ)) ^ 9) := by
        refine Finset.sum_le_sum fun k _ => ?_
        push_cast
        rw [show (k : ℝ) + (M + 1) = M + k + 1 by ring, show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        exact inv_pow_ten_le_telescope (by positivity)
    _ = 1 / (M : ℝ) ^ 9 - 1 / ((M : ℝ) + N) ^ 9 := by
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((M : ℝ) + k) ^ 9)]
        simp
    _ ≤ 1 / (M : ℝ) ^ 9 := sub_le_self _ (by positivity)

private lemma abs_moebius_tail_le {M : ℕ} (hM : 1 ≤ M) :
    |∑' k, moebiusTerm (k + (M + 1))| ≤ 1 / (M : ℝ) ^ 9 := by
  have hb : Summable fun k : ℕ => 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 10) (M + 1)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : Summable fun k => moebiusTerm (k + (M + 1)) :=
    (summable_nat_add_iff (f := moebiusTerm) (M + 1)).2 summable_moebiusTerm
  have hb3 : ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_tail_inv_pow_ten_le hM)
  have hab (k : ℕ) := abs_le.1 (abs_moebiusTerm_le (k + (M + 1)))
  rw [abs_le]
  constructor
  · have := hb.neg.tsum_le_tsum (fun k => (hab k).1) ha
    rw [tsum_neg] at this
    linarith
  · linarith [ha.tsum_le_tsum (fun k => (hab k).2) hb]

theorem moebius_partial_sum_error : MoebiusZetaTenTailBound := by
  intro M hM
  have hS : 1 / zetaTen = ∑' n, moebiusTerm n :=
    (eq_one_div_of_mul_eq_one_right zetaTen_mul_tsum_moebius).symm
  have hsplit := summable_moebiusTerm.sum_add_tsum_nat_add (M + 1)
  have hIcc : ∑ d ∈ Finset.Icc 1 M, (moebius d : ℝ) / (d : ℝ) ^ 10 =
      ∑ d ∈ Finset.range (M + 1), moebiusTerm d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp [moebiusTerm]
    rfl
  rw [hIcc, hS, ← hsplit, sub_add_cancel_left, abs_neg]
  exact abs_moebius_tail_le hM

end ArithmeticResults.DiscriminantCounting
