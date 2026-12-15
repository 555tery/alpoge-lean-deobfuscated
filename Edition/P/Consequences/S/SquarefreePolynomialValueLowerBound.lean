/- Reading edition
Transfers a lower bound for nonzero squarefree polynomial values on an interval to a count
over the first N positive integers with explicit constants.
-/

module
public import P.Consequences.S.SquarefreeValuesAndSquareClasses

@[expose] public section

namespace ArithmeticResults

open Polynomial PolynomialSieveBounds Finset

open scoped Classical in
private lemma squarefree_interval_count_le_initial (f : ℤ[X]) {M N : ℕ} (hMN : 2 * M ≤ N) :
    powerFreeIntervalCount f 2 M M ≤
      ((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card := by
  unfold powerFreeIntervalCount
  refine card_le_card_of_injOn Int.toNat ?_ ?_
  · intro m hm
    rw [mem_coe, mem_filter, mem_Ioc] at hm
    rw [mem_coe, mem_filter, mem_Icc]
    have h0 : 0 ≤ m := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.toNat_of_nonneg h0]
    exact hm.2
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Ioc] at ha hb
    omega

private lemma lower_bound_of_interval_estimate {t c M N x : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (hc : 1 / (2 * t) ≤ c) (hN : N ≤ 4 * M) (hx : c * M - M / (4 * t + 1) ≤ x) :
    N / (16 * t) ≤ x := by
  have h1 : M / (4 * t + 1) ≤ M / (4 * t) :=
    div_le_div_of_nonneg_left hM (by positivity) (by linarith)
  have h2 : 1 / (2 * t) * M ≤ c * M := mul_le_mul_of_nonneg_right hc hM
  have h3 : 1 / (2 * t) * M - M / (4 * t) = M / (4 * t) := by
    field_simp
    ring
  have h4 : N / (16 * t) ≤ M / (4 * t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

open scoped Classical in
theorem squarefree_count_of_interval_bounds : EstimatesToSquarefreeCount := by
  intro K hI hD f hf H hH hfix N hN
  unfold squarefreeValueThreshold at hN
  have hG : powerFreeIntervalThreshold K f.natDegree H 2 0
      (4 * 4 ^ (2 * densityPrimeCutoff f.natDegree H)) ≤ N / 2 := by
    have : powerFreeExistenceThreshold K f.natDegree H 2 = powerFreeIntervalThreshold K f.natDegree H 2 0
        (4 * 4 ^ (2 * densityPrimeCutoff f.natDegree H)) := rfl
    omega
  have hCount := hI f hf H hH 2 le_rfl 0 _ (N / 2) (N / 2) hG (by simp) le_rfl
  have hc := hD f hf H hH 2 le_rfl hfix
  have hle := squarefree_interval_count_le_initial f (M := N / 2) (N := N) (by omega)
  have h4 : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 4 * (N / 2))
  unfold powerFreeDensityLowerBound at hc
  unfold squarefreeDensityDenominator
  generalize N / 2 = M at hCount hle h4
  generalize densityPrimeCutoff f.natDegree H = B at hCount hc ⊢
  have hle' : (powerFreeIntervalCount f 2 M M : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n : ℕ => IsPowerFree 2 (f.eval (n : ℤ))).card : ℝ) := by
    exact_mod_cast hle
  push_cast at hCount ⊢
  have hx := (abs_le.mp hCount).1
  refine le_trans (lower_bound_of_interval_estimate (t := (4 : ℝ) ^ (2 * B)) (M := (M : ℝ))
    (by positivity) (by positivity) hc h4 ?_) hle'
  linarith

end ArithmeticResults
