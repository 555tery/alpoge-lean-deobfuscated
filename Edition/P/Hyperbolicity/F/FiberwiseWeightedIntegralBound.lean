/- Reading edition
Splits Lebesgue integrals over ℂⁿ⁺¹ into fiber integrals over the first coordinate, and
bounds an integral by π times a fiber bound when support lies in unit disks.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.FiberwiseWeightedIntegral
open ArithmeticCore.Hyperbolic2
variable {n : ℕ}

theorem lintegral_fin_cons_split {f : ComplexVec (n + 1) → ENNReal} (hf : AEMeasurable f) :
    ∫⁻ q, f q = ∫⁻ ξ : ComplexVec n, ∫⁻ s : ℂ, f (Fin.cons s ξ) := by
  have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0).symm
  have h1 : ∫⁻ q, f q = ∫⁻ p : ℂ × ComplexVec n,
      f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0).symm p)
        ∂((volume : Measure ℂ).prod volume) :=
    (hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) f).symm
  rw [h1, lintegral_prod_symm]
  · congr 1
    funext ξ
    congr 1
    funext s
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · exact hf.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving

theorem aemeasurable_indicator_weight {m : ℕ} {Ω : Set (ComplexVec m)} (hOmegaOpen5 : IsOpen Ω) {K u : ComplexVec m → ℝ}
    (hK : ContinuousOn K Ω) (hu : UpperSemicontinuousOn u Ω) :
    AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-u q))) := by
  have hsplit : (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-u q))) =
      (Ω.indicator fun q => ENNReal.ofReal (K q)) * Ω.indicator fun q => ENNReal.ofReal (Real.exp (-u q)) := by
    funext q
    by_cases hq : q ∈ Ω
    · simp [hq, ENNReal.ofReal_mul' (Real.exp_pos _).le]
    · simp [hq]
  rw [hsplit]
  refine AEMeasurable.mul ?_ ?_
  · exact (aemeasurable_indicator_iff hOmegaOpen5.measurableSet).2
      ((ENNReal.continuous_ofReal.comp_continuousOn hK).aemeasurable hOmegaOpen5.measurableSet)
  · refine (LowerSemicontinuous.measurable fun x => ?_).aemeasurable
    by_cases hx : x ∈ Ω
    · have huSpec : UpperSemicontinuousAt u x := fun y hy => by
        simpa [nhdsWithin_eq_nhds.2 (hOmegaOpen5.mem_nhds hx)] using hu x hx y hy
      have hG : LowerSemicontinuousAt (fun q => ENNReal.ofReal (Real.exp (-u q))) x :=
        ContinuousAt.comp_upperSemicontinuousAt_antitone
          (g := fun a : ℝ => ENNReal.ofReal (Real.exp (-a)))
          (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt huSpec
          (fun a b hab => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hab)))
      intro y hy
      rw [indicator_of_mem hx] at hy
      filter_upwards [hG y hy, hOmegaOpen5.mem_nhds hx] with x' hx' hMem25
      rwa [indicator_of_mem hMem25]
    · intro y hy
      simp [indicator_of_notMem hx] at hy

theorem lintegral_le_pi_mul_of_unit_disk_fibers {f : ComplexVec (n + 1) → ENNReal} (hf : AEMeasurable f) (c : ComplexVec n → ℂ)
    (k : ComplexVec n → ENNReal) (hSupp7 : ∀ q, f q ≠ 0 → ‖q 0 - c (Fin.tail q)‖ ≤ 1 ∧ f q ≤ k (Fin.tail q)) :
    ∫⁻ q, f q ≤ NNReal.pi * ∫⁻ ξ, k ξ := by
  rw [lintegral_fin_cons_split hf, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun ξ => ?_
  calc ∫⁻ s : ℂ, f (Fin.cons s ξ)
      ≤ ∫⁻ s : ℂ, (closedBall (c ξ) 1).indicator (fun _ => k ξ) s := by
        refine lintegral_mono fun s => ?_
        by_cases h0 : f (Fin.cons s ξ) = 0
        · simp [h0]
        · obtain ⟨h1, h2⟩ := hSupp7 _ h0
          simp only [Fin.cons_zero, Fin.tail_cons] at h1 h2
          rw [indicator_of_mem (mem_closedBall.2 (by rwa [dist_eq_norm]))]
          exact h2
    _ = NNReal.pi * k ξ := by
        rw [lintegral_indicator_const measurableSet_closedBall, Complex.volume_closedBall]
        simp [mul_comm]

end ArithmeticCore.Hyperbolic2.FiberwiseWeightedIntegral
