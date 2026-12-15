/- Reading edition
Rescales a peak holomorphic section result for weights with pinched Levi form to arbitrary
balls, giving a holomorphic function with unit local mass and Gaussian decay of its
weighted squared norm.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.B.BallCoveringByRescaling

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.RescaledPeakSection

open ArithmeticCore.Hyperbolic2

private theorem levi_real_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E)
    (t : ℝ) : leviForm2 f y (t • v) = t ^ 2 * leviForm2 f y v := by
  have hI : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  unfold leviForm2
  rw [hI]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem rescaled_weighted_peak_section (hL : leviFormCalculus) {n : ℕ} {l Λ C : ℝ}
    (hC : ∀ R ≥ (3 : ℝ), ∀ v : ComplexVec n → ℝ, ContDiffOn ℝ ∞ v (ball 0 R) →
      (∀ y ∈ ball 0 R, ∀ u, l * normSq2 u ≤ leviForm2 v y u ∧ leviForm2 v y u ≤ Λ * normSq2 u) →
      ∃ h : ComplexVec n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ mass2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
        ∀ y ∈ ball (0 : ComplexVec n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2))
    {V : ComplexVec n → ℝ} {y : ComplexVec n} {s R : ℝ} (hs : 0 < s) (hR : 3 ≤ R)
    (hV : ∀ z ∈ ball y (R * s), ContDiffAt ℝ ∞ V z ∧
      ∀ u, l * normSq2 u ≤ s ^ 2 * leviForm2 V z u ∧ s ^ 2 * leviForm2 V z u ≤ Λ * normSq2 u) :
    ∃ H : ComplexVec n → ℂ, DifferentiableOn ℂ H (ball y (R * s)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)) ∧
      ∀ z ∈ ball y ((R - 1) * s), ‖H z‖ ^ 2 * Real.exp (-V z) ≤
        C * Real.exp (-(l / 8) * (‖z - y‖ / s) ^ 2) := by
  set g : ComplexVec n → ComplexVec n := fun ζ => y + (s : ℂ) • ζ with hg
  have hgs : ∀ ζ : ComplexVec n, g ζ = y + s • ζ := fun ζ => by simp only [hg, Complex.coe_smul]
  have hmem : ∀ ζ ∈ ball (0 : ComplexVec n) R, g ζ ∈ ball y (R * s) := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rw [hgs, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖ζ‖ < s * R := mul_lt_mul_of_pos_left hζ hs
      _ = R * s := mul_comm _ _
  have hgd : ∀ ζ : ComplexVec n, HasFDerivAt g ((s : ℂ) • ContinuousLinearMap.id ℂ (ComplexVec n)) ζ := fun ζ =>
    ((hasFDerivAt_id ζ).const_smul (s : ℂ)).const_add y
  have hga : ∀ ζ : ComplexVec n, AnalyticAt ℂ g ζ := fun ζ =>
    analyticAt_const.add (analyticAt_id.const_smul (c := (s : ℂ)))
  have hSign5 : ContDiff ℝ ∞ g := by
    have : g = fun ζ => y + s • ζ := funext hgs
    rw [this]
    exact contDiff_const.add (contDiff_id.const_smul s)
  set v : ComplexVec n → ℝ := V ∘ g with hWitness
  have hvc : ContDiffOn ℝ ∞ v (ball 0 R) := fun ζ hζ =>
    ((hV _ (hmem ζ hζ)).1.comp ζ hSign5.contDiffAt).contDiffWithinAt
  have hLevi : ∀ ζ ∈ ball (0 : ComplexVec n) R, ∀ u, leviForm2 v ζ u = s ^ 2 * leviForm2 V (g ζ) u := by
    intro ζ hζ u
    rw [hWitness, hL.2.1 (ComplexVec n) (ComplexVec n) V g ζ u ((hV _ (hmem ζ hζ)).1.of_le (by norm_cast)) (hga ζ),
      (hgd ζ).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
    exact levi_real_smul V (g ζ) u s
  obtain ⟨h, hHAux6, hhProp, hProdSpec⟩ := hC R hR v hvc fun ζ hζ u => by
    rw [hLevi ζ hζ u]
    exact (hV _ (hmem ζ hζ)).2 u
  have hinv : ∀ z : ComplexVec n, g (s⁻¹ • (z - y)) = z := fun z => by
    rw [hgs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hinv' : ∀ ζ : ComplexVec n, s⁻¹ • (y + s • ζ - y) = ζ := fun ζ => by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨fun z => h (s⁻¹ • (z - y)), ?_, ?_, ?_⟩
  · refine hHAux6.comp ((differentiable_id.sub_const y).const_smul s⁻¹).differentiableOn ?_
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    show s⁻¹ • (z - y) ∈ ball (0 : ComplexVec n) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_lt_iff₀ hs]
    linarith
  · rw [BallCoveringByRescaling.lintegral_ball_rescale _ y hs]
    have : ∫⁻ ζ in ball (0 : ComplexVec n) 1, ENNReal.ofReal (‖h (s⁻¹ • (y + s • ζ - y))‖ ^ 2 *
        Real.exp (-V (y + s • ζ))) = mass2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v := by
      unfold mass2
      congr 1
      funext ζ
      rw [hinv', hWitness, Function.comp_apply, hgs]
    rw [this]
    calc ENNReal.ofReal (s ^ (2 * n)) = ENNReal.ofReal (s ^ (2 * n)) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hζ : s⁻¹ • (z - y) ∈ ball (0 : ComplexVec n) (R - 1) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        inv_mul_lt_iff₀ hs]
      linarith
    have key := hProdSpec _ hζ
    rw [hWitness, Function.comp_apply, hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at key
    simpa only [div_eq_inv_mul] using key

end ArithmeticCore.Hyperbolic2.RescaledPeakSection
