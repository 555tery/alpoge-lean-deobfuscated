/- Reading edition
Defines the entropy gap and admissible parameters, then combines two finite sum estimates
to bound paired entropy gaps using tail weights.
-/

module
public import P.Consequences.C.ConditionalIntegerTailDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.EntropyGapBounds
open Finset Real IntegerTailDefinitions

def entropyGap (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def AdmissibleEntropyParameters (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * tailWeight (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * tailWeight (θ / τ + 2 * θ) ≤ ε / 256

private theorem mul_log_ratio_le_sub {a s q : ℝ} (ha : 0 ≤ a) (has_transfer : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le has_transfer
  · have hs : 0 < s := lt_of_lt_of_le h has_transfer
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem mul_log_le_mul_log_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem log_inv_one_sub_le_two_mul {q : ℝ} (hqPos2 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem entropy_gap_le_log_inv_sum {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hqPos2 : 0 < q) (hqLower : q < 1) :
    entropyGap a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := mul_log_ratio_le_sub ha (le_add_of_nonneg_right hb) hqPos2
  have h2 := mul_log_ratio_le_sub hb (le_add_of_nonneg_left ha) (sub_pos.mpr hqLower)
  unfold entropyGap
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem entropy_gap_nonneg2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ entropyGap a b := by
  have h1 := mul_log_le_mul_log_add ha hb
  have h2 := mul_log_le_mul_log_add hb ha
  rw [add_comm b a] at h2
  unfold entropyGap
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem sum_entropy_gap_small_left {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (hCNonneg : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hUpperBound2 : ∀ k ∈ s, D k ≤ m) (hTheta : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (hpPow : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, entropyGap (C k) (D k) ≤ 2 * n * (tailWeight (2 * θ) * (m * tailWeight (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpPow
  set q := 2 * θ * p / m with hq
  have hqPos2 : 0 < q := by positivity
  have hqLower : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have hLogQBound : Real.log (1 / (1 - q)) ≤ 2 * q := log_inv_one_sub_le_two_mul hqPos2.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ hqPos2]; linarith)
  have step : ∀ k ∈ s, entropyGap (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := entropy_gap_le_log_inv_sum (hCNonneg k hk) (hD0 k hk) hqPos2 (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left hLogQBound (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (hUpperBound2 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, entropyGap (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, entropyGap (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hRatioBound5 : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have hLogBound2 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : tailWeight (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold tailWeight; ring
  have hφ2 : m * tailWeight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold tailWeight
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hLBound2 : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpPow
    linarith
  rw [hφ1, hφ2]
  rw [hRatioBound5, hLogBound2] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem sum_entropy_gap_small_right {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (hNonneg : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (hAMem : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (hLeOne : ε ≤ 1)
    (hTheta : 0 < θ) (hθ : θ ≤ 1 / 16) (hTauNonneg : 0 < τ) (hLogBound28 : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (hPhiXiEq : 2 * tailWeight (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (hpPow : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, entropyGap (A k) (B k) ≤ ε / 256 * n * (m * tailWeight (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp hpPow
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * tailWeight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold tailWeight
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp hpPow
    linarith
  have hSum10 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hAMem k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with hUpper | hEstimate4
  ·
    set o := ε / 256 with ho
    have hONonneg : 0 < o := by positivity
    have hoLeOne : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := log_inv_one_sub_le_two_mul hONonneg.le hoLeOne
    have hLowerBound : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, entropyGap (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := entropy_gap_le_log_inv_sum (hNonneg k hk) (hB0 k hk) hONonneg (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, entropyGap (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, entropyGap (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hSum10 _ hLowerBound
    have hTau3 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ hTauNonneg hp]; linarith
    have hLabelBound : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (hLogBound28.trans (mul_le_mul_of_nonneg_left hTau3 hONonneg.le)) hp.le
      linarith
    have hTwoLe := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left hLabelBound hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have e3 : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, e3, hTwoLe, hsum]
  ·
    set ξ := θ / τ + 2 * θ with hXiDef
    have hXiNeZero : 0 < ξ := by positivity
    have hLogInvBound : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := log_inv_one_sub_le_two_mul hXiNeZero.le hξ
    have hLowerBound : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ hXiNeZero]; linarith)
    have step : ∀ k ∈ s, entropyGap (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := entropy_gap_le_log_inv_sum (hNonneg k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left hLogInvBound (hNonneg k hk)
      linarith
    have hSumBound34 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have hThetaMulBound2 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hTauNonneg]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [hXiDef]; nlinarith
    have hsum : ∑ k ∈ s, entropyGap (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, entropyGap (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact hSum10 _ (by positivity)
    have hφ : tailWeight ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold tailWeight; rw [one_div, Real.log_inv]; ring
    rw [hφ] at hPhiXiEq
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left hPhiXiEq (by positivity)
    have e3 : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have hEstimate12 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have hRelBound : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg hRelBound e3, mul_nonneg hRelBound hEstimate12]

theorem sum_paired_entropy_gaps_le {ε θ : ℝ} (hε : 0 < ε) (hLeOne : ε ≤ 1) (hθ : AdmissibleEntropyParameters ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (hNonneg : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (hCNonneg : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (hAMem : ∀ k ∈ s, A k ≤ p) (hUpperBound2 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (hpPow : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (entropyGap (A k) (B k) + entropyGap (C k) (D k)) ≤
      ε / 128 * n * (m * tailWeight (p / m) + m * w) := by
  obtain ⟨hTheta, hTheta8, hThetaAux23, τ, hTauNonneg, -, hLogBound28, hξ, hPhiXiEq⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (hAMem k hk) (hNonneg k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum hCNonneg hk).trans hCs) (hCNonneg k hk)
    have hz : ∑ k ∈ s, (entropyGap (A k) (B k) + entropyGap (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, entropyGap]
    rw [hz]
    have hm0 : 0 ≤ m := hpPow
    simp only [zero_div, tailWeight, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp hpPow
    have hCD := sum_entropy_gap_small_left s n hs C D hCNonneg hD0 hUpperBound2 hTheta hTheta8 hp hpPow hC
    have hAB := sum_entropy_gap_small_right s n hs A B hNonneg hB0 hAMem hε hLeOne hTheta hTheta8 hTauNonneg
        hLogBound28 hξ hPhiXiEq hp hpPow hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * tailWeight (p / m) := by
      have hφ2 : m * tailWeight (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold tailWeight
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp hpPow
        linarith
      rw [hφ2]
      nlinarith
    set M := m * tailWeight (p / m)
    have hMBound7 : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right hThetaAux23 hMBound7
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, hMBound7, hmw]

end ArithmeticResults.SumProduct2.EntropyGapBounds
