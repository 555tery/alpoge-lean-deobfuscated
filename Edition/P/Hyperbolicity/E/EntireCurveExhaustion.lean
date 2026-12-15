/- Reading edition
Glues holomorphic curves on growing disks, related by exponential rescalings and lying in
a scaling-invariant set, into an entire curve in the set whose first jet at zero matches
up to scaling.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder NNReal ENNReal

namespace ArithmeticCore.Hyperbolic2.EntireCurveExhaustion

private lemma exists_entire_approx_on_ball {φ : ℂ → ℂ} {m : ℕ} (hφ : DifferentiableOn ℂ φ (ball 0 (m + 1))) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ z ∈ ball (0 : ℂ) (m + 1 / 2), ‖φ z - E z‖ ≤ (1 / 2) ^ m := by
  set R : ℝ≥0 := (m : ℝ≥0) + 3 / 4 with hRDef
  have hRStep : (R : ℝ) = m + 3 / 4 := by rw [hRDef]; push_cast; ring
  have hR : (0 : ℝ≥0) < R := by rw [hRDef]; positivity
  have hd : DifferentiableOn ℂ φ (closedBall 0 R) :=
    hφ.mono (closedBall_subset_ball (by rw [hRStep]; linarith))
  have hp := hd.hasFPowerSeriesOnBall hR
  set r' : ℝ≥0 := (m : ℝ≥0) + 1 / 2 with hrDef3
  have hrPrime : (r' : ℝ) = m + 1 / 2 := by rw [hrDef3]; push_cast; ring
  have hlt : (r' : ℝ≥0∞) < R := by
    rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, hRStep, hrPrime]; linarith
  have hu := hp.tendstoUniformlyOn hlt
  have hε : (0 : ℝ) < (1 / 2) ^ m := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp hu _ hε).exists
  set p := cauchyPowerSeries φ 0 R
  have key : ∀ (k : ℕ) (z : ℂ), p k (fun _ => z) = z ^ k • p k (fun _ => 1) := by
    intro k z
    have := (p k).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    simpa only [smul_eq_mul, mul_one] using this
  refine ⟨fun z => p.partialSum n z, ?_, ?_⟩
  · have : (fun z => p.partialSum n z) = fun z => ∑ k ∈ Finset.range n, z ^ k • p k (fun _ => 1) := by
      funext z
      exact Finset.sum_congr rfl fun k _ => key k z
    rw [this]
    fun_prop
  · intro z hz
    have hz' : z ∈ ball (0 : ℂ) r' := by rw [hrPrime]; exact hz
    have := hn z hz'
    rw [zero_add, dist_eq_norm] at this
    exact this.le

theorem exists_entire_curve_in_cone {N : ℕ} {S : Set (ComplexVec N)} (hS : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    (L : ℕ → ℂ → ComplexVec N) (ψ : ℕ → ℂ → ℂ)
    (hL : ∀ m : ℕ, DifferentiableOn ℂ (L m) (ball 0 (m + 1)))
    (hBallMem5 : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) (m + 1), L m z ∈ S)
    (hψ : ∀ m : ℕ, DifferentiableOn ℂ (ψ m) (ball 0 (m + 1)))
    (hrel : ∀ m : ℕ, ∀ z ∈ ball (0 : ℂ) (m + 1), L (m + 1) z = exp (ψ m z) • L m z) :
    ∃ f : ℂ → ComplexVec N, Differentiable ℂ f ∧ (∀ z, f z ∈ S) ∧
      ∃ c a : ℂ, c ≠ 0 ∧ f 0 = c • L 0 0 ∧ deriv f 0 = c • deriv (L 0) 0 + a • L 0 0 := by
  choose E hE hSecondEst2 using fun m => exists_entire_approx_on_ball (hψ m)
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℂ → ℂ, T = fun K z => ∑' j, (ψ (j + K) z - E (j + K) z) := ⟨_, rfl⟩
  have hbound : ∀ (K j : ℕ), ∀ z ∈ ball (0 : ℂ) (K + 1 / 2),
      ‖ψ (j + K) z - E (j + K) z‖ ≤ (1 / 2) ^ j := by
    intro K j z hz
    refine (hSecondEst2 (j + K) z (ball_subset_ball ?_ hz)).trans ?_
    · push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hsum : Summable (fun j : ℕ => ((1 : ℝ) / 2) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hTDiff : ∀ K : ℕ, DifferentiableOn ℂ (T K) (ball 0 (K + 1 / 2)) := by
    intro K
    rw [hT]
    refine differentiableOn_tsum_of_summable_norm hsum (fun j => ?_) isOpen_ball (hbound K)
    refine ((hψ (j + K)).mono (ball_subset_ball ?_)).sub (hE (j + K)).differentiableOn
    push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hTBall : ∀ K : ℕ, ∀ z ∈ ball (0 : ℂ) (K + 1 / 2),
      T K z = (ψ K z - E K z) + T (K + 1) z := by
    intro K z hz
    have hs : Summable (fun j => ψ (j + K) z - E (j + K) z) :=
      Summable.of_norm_bounded hsum (fun j => hbound K j z hz)
    rw [hT]
    simp only
    rw [hs.tsum_eq_zero_add, zero_add]
    congr 1
    congr 1
    funext j
    rw [show j + 1 + K = j + (K + 1) by omega]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℂ → ℂ, Φ = fun K z => -(∑ j ∈ Finset.range K, E j z) + T K z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ → ComplexVec N, F = fun K z => exp (Φ K z) • L K z := ⟨_, rfl⟩
  have hPhiDiff : ∀ K : ℕ, DifferentiableOn ℂ (Φ K) (ball 0 (K + 1 / 2)) := by
    intro K
    rw [hΦ]
    refine DifferentiableOn.add (DifferentiableOn.neg ?_) (hTDiff K)
    exact (Differentiable.fun_sum fun j _ => hE j).differentiableOn
  have hDiff11 : ∀ K : ℕ, DifferentiableOn ℂ (F K) (ball 0 (K + 1 / 2)) := by
    intro K
    rw [hF]
    exact ((hPhiDiff K).cexp).smul ((hL K).mono (ball_subset_ball (by linarith)))
  have hStep17 : ∀ K : ℕ, ∀ z ∈ ball (0 : ℂ) (K + 1 / 2), F (K + 1) z = F K z := by
    intro K z hz
    have hz' : z ∈ ball (0 : ℂ) (K + 1) := ball_subset_ball (by linarith) hz
    rw [hF, hΦ]
    simp only
    rw [hrel K z hz', smul_smul, ← Complex.exp_add, Finset.sum_range_succ, hTBall K z hz]
    congr 2
    ring
  have hmono : ∀ (K d : ℕ), ∀ z ∈ ball (0 : ℂ) (K + 1 / 2), F (K + d) z = F K z := by
    intro K d
    induction d with
    | zero => intro z _; rfl
    | succ d ih =>
      intro z hz
      rw [← add_assoc, hStep17 (K + d) z (ball_subset_ball (by push_cast; linarith
        [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hz), ih z hz]
  have hceil : ∀ z : ℂ, z ∈ ball (0 : ℂ) ((⌈‖z‖⌉₊ : ℕ) + 1 / 2) := by
    intro z
    rw [mem_ball_zero_iff]
    linarith [Nat.le_ceil ‖z‖]
  have hfeq : ∀ (K : ℕ), ∀ z ∈ ball (0 : ℂ) (K + 1 / 2), F ⌈‖z‖⌉₊ z = F K z := by
    intro K z hz
    rcases le_total ⌈‖z‖⌉₊ K with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hmono _ d z (hceil z)).symm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      rw [hd]
      exact hmono K d z hz
  have hloc : ∀ (K : ℕ), ∀ z ∈ ball (0 : ℂ) (K + 1 / 2), (fun w => F ⌈‖w‖⌉₊ w) =ᶠ[𝓝 z] F K := by
    intro K z hz
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hfeq K w hw
  refine ⟨fun z => F ⌈‖z‖⌉₊ z, ?_, ?_, ?_⟩
  · intro z
    exact ((hDiff11 _).differentiableAt (isOpen_ball.mem_nhds (hceil z))).congr_of_eventuallyEq
      (hloc _ z (hceil z))
  · intro z
    have hz := hceil z
    show F ⌈‖z‖⌉₊ z ∈ S
    rw [hF]
    exact hS _ (hBallMem5 _ z (ball_subset_ball (by linarith) hz)) _ (Complex.exp_ne_zero _)
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (((0 : ℕ) : ℝ) + 1 / 2) := by
      rw [mem_ball_zero_iff]; norm_num
    have hPhi : HasDerivAt (Φ 0) (deriv (Φ 0) 0) 0 :=
      ((hPhiDiff 0).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hLBound : HasDerivAt (L 0) (deriv (L 0) 0) 0 :=
      ((hL 0).differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; norm_num))).hasDerivAt
    have hDerivative := hPhi.cexp.smul hLBound
    refine ⟨exp (Φ 0 0), exp (Φ 0 0) * deriv (Φ 0) 0, Complex.exp_ne_zero _, ?_, ?_⟩
    · show F ⌈‖(0 : ℂ)‖⌉₊ 0 = _
      rw [hfeq 0 0 h0, hF]
    · rw [(hloc 0 0 h0).deriv_eq, hF]
      exact hDerivative.deriv

end ArithmeticCore.Hyperbolic2.EntireCurveExhaustion
