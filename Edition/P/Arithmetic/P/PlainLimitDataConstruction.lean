/- Reading edition
Constructs plain limit data with prescribed J, b, C and c0 from degree assumptions,
logarithmic growth conditions and the supplied compatibility hypothesis.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly MetricCone AuxiliaryTheory.CoordinateModels.FrameApproximation

theorem exists_plain_limit_data : plainLimitDataFromFrameLifts := by
  classical
  intro A d c₀ n b C J hA hB hJLarge
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hLogJThree : 3 ≤ Real.log J := by linarith
  have hJTwenty : (20 : ℝ) ≤ J := hB.powerBound3
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.twenty_le_b
  obtain ⟨hη, hEtaBound⟩ := eta_of_scale_bounds hLogJThree
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * etaOfScale J < 1 - 1 / 2 := by
    have e1 : etaOfScale J ≤ 1 / 400 := by
      rw [etaOfScale, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := geometricGrid (1 / 2) (etaOfScale J) (Real.log J ^ b) with hΛ
  have mem := mem_scales_bounds h0 h1 hη hEtaBound hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := hJLarge Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (scales_separated h0 hη hEtaBound hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.t_pow_le_j
    have hJSqLe : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' frameApproximation using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_frame_approx_of_density (hKN P h.1 h.2).2 hη.le (scales_nonempty h0 h1 hη hEtaBound hL small)
      (scale_windows_subset_interior h0 h1 hη hEtaBound low (high.trans h.1)) (scales_card_mul_variance_le_two h0 h1 hη hEtaBound) (lam := ceilLogPow b J)
      fun l hl => (mem l hl).2.trans log_pow_le_ceil
  let ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then schemeTensor (𝒥 P h.1 h.2) else fun _ _ => 0
  let localData : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have hData : ScaleHypotheses d b C J Λ ζ := ⟨hLogJThree, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (scales_card_le h0 h1 hη hEtaBound).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [etaOfScale, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have hPrimeInterval2 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      FrameApproximationData (etaOfScale J) Λ (ceilLogPow b J) (localData P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (frameApproximation P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, localData, hData, hPrimeInterval2⟩, rfl, rfl, rfl, rfl⟩

end ArithmeticCore.E.Setup2
