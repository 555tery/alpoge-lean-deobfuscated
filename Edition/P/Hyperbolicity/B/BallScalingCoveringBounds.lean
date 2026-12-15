/- Reading edition
Computes how ball volumes in ℂⁿ scale with radius, and proves a covering bound comparing Λ
times the volume of a set with 3²ⁿ times a total integral when local averages exceed Λ.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.LeviEnergyComparison

private lemma finrank_real_complex_space (n : ℕ) : Module.finrank ℝ (ComplexVec n) = 2 * n := by
  simp [ComplexVec, Module.finrank_pi_fintype, Complex.finrank_real_complex, mul_comm]

theorem volume_ball_mul_radius {n : ℕ} (y : ComplexVec n) {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    volume (ball y (c * τ)) = ENNReal.ofReal (c ^ (2 * n)) * volume (ball y τ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : ball y (c * τ) = univ := by
      ext z; simp [Subsingleton.elim z y, mul_pos hc hτ]
    have h2 : ball y τ = univ := by
      ext z; simp [Subsingleton.elim z y, hτ]
    simp [h1, h2]
  · have : Nontrivial (ComplexVec n) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    rw [Measure.addHaar_ball_mul volume y hc.le τ, Measure.addHaar_ball_center volume y τ,
      finrank_real_complex_space]

theorem volume_le_of_local_average_exceeds {n : ℕ} (f : ComplexVec n → ENNReal) (S : Set (ComplexVec n)) (R : ℝ)
    (Λ : ENNReal) (h : ∀ y ∈ S, ∃ τ ∈ Ioc (0 : ℝ) R, Λ * volume (ball y τ) < ∫⁻ z in ball y τ, f z) :
    Λ * volume S ≤ ENNReal.ofReal (3 ^ (2 * n)) * ∫⁻ z, f z := by
  set t : Set (ComplexVec n × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ Ioc (0 : ℝ) R ∧
    Λ * volume (ball p.1 p.2) < ∫⁻ z in ball p.1 p.2, f z} with ht
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : ComplexVec n × ℝ => ball p.1 p.2) t (fun p => p.2) 2 one_lt_two
    (fun p hp => hp.2.1.1.le) R (fun p hp => hp.2.1.2)
    (fun p hp => nonempty_ball.2 hp.2.1.1)
  have hu : u.Countable := hud.countable_of_isOpen (fun p _ => isOpen_ball)
    (fun p hp => nonempty_ball.2 (hut hp).2.1.1)
  have hSumNondeg : S ⊆ ⋃ p ∈ u, ball p.1 (3 * p.2) := by
    intro y hy
    obtain ⟨τ, hτ, hRegular20⟩ := h y hy
    obtain ⟨q, hQLower2, ⟨x, hx1, hx2⟩, hle⟩ := hcov (y, τ) ⟨hy, hτ, hRegular20⟩
    refine mem_biUnion hQLower2 ?_
    rw [mem_ball] at hx1 hx2 ⊢
    calc dist y q.1 ≤ dist y x + dist x q.1 := dist_triangle _ _ _
      _ < τ + q.2 := by rw [dist_comm]; exact add_lt_add hx1 hx2
      _ ≤ 3 * q.2 := by simp only at hle; linarith
  calc Λ * volume S ≤ Λ * ∑' p : u, volume (ball p.1.1 (3 * p.1.2)) :=
        by gcongr; exact (measure_mono hSumNondeg).trans (measure_biUnion_le volume hu _)
    _ = ENNReal.ofReal (3 ^ (2 * n)) * ∑' p : u, Λ * volume (ball p.1.1 p.1.2) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1; ext p
        rw [volume_ball_mul_radius p.1.1 three_pos (hut p.2).2.1.1]; ring
    _ ≤ ENNReal.ofReal (3 ^ (2 * n)) * ∑' p : u, ∫⁻ z in ball p.1.1 p.1.2, f z := by
        gcongr with p
        exact (hut p.2).2.2.le
    _ = ENNReal.ofReal (3 ^ (2 * n)) * ∫⁻ z in ⋃ p ∈ u, ball p.1 p.2, f z := by
        rw [lintegral_biUnion hu (fun p _ => measurableSet_ball) hud]
    _ ≤ ENNReal.ofReal (3 ^ (2 * n)) * ∫⁻ z, f z := by
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

end ArithmeticCore.Hyperbolic2.LeviEnergyComparison
