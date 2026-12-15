/- Reading edition
Gives a pointwise bound on differences of a quadratically Lipschitz functional evaluated
along compactly supported vector fields, used to prove integrability and L² continuity of
the associated integral functional.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Filter Topology

namespace ArithmeticCore.Hyperbolic2.QuadraticFunctionalContinuity

variable {n : ℕ}

private lemma pointwise_quadratic_diff_bound2 {ι : Type} [Fintype ι] (G : ComplexVec n → (ι → ℂ) → ℝ)
    (K : Set (ComplexVec n)) (C : ℝ)
    (hlip : ∀ y ∈ K, ∀ a b, |G y a - G y b| ≤ C * (‖a - b‖ * (‖a‖ + ‖b‖)))
    {a b : ComplexVec n → ι → ℂ} (haK : ∀ y ∉ K, a y = 0) (hbSupp : ∀ y ∉ K, b y = 0) (y : ComplexVec n) :
    ‖G y (a y) - G y (b y)‖ ≤ C * (‖a y - b y‖ * (‖a y‖ + ‖b y‖)) := by
  by_cases hy : y ∈ K
  · rw [Real.norm_eq_abs]
    exact hlip y hy _ _
  · simp [haK y hy, hbSupp y hy]

private lemma integrable_of_quadratic_lipschitz {ι : Type} [Fintype ι] (G : ComplexVec n → (ι → ℂ) → ℝ)
    (hG : Continuous (Function.uncurry G)) (K : Set (ComplexVec n)) (C : ℝ)
    (hlip : ∀ y ∈ K, ∀ a b, |G y a - G y b| ≤ C * (‖a - b‖ * (‖a‖ + ‖b‖)))
    (hGZero10 : ∀ y, G y 0 = 0) {a : ComplexVec n → ι → ℂ} (ha : MemLp a 2) (haK : ∀ y ∉ K, a y = 0) :
    Integrable (fun y => G y (a y)) := by
  have hm : AEStronglyMeasurable (fun y => G y (a y)) volume :=
    hG.comp_aestronglyMeasurable₂ aestronglyMeasurable_id ha.aestronglyMeasurable
  have hMemLp : MemLp a ((2 : ℕ) : ENNReal) := by simpa using ha
  refine Integrable.mono' ((hMemLp.integrable_norm_pow (by norm_num)).const_mul C) hm
    (Eventually.of_forall fun y => ?_)
  have h := pointwise_quadratic_diff_bound2 G K C hlip haK (b := fun _ => 0) (fun _ _ => rfl) y
  simpa [hGZero10, sq] using h

theorem tendsto_integral_of_L2_convergence {ι : Type} [Fintype ι] (G : ComplexVec n → (ι → ℂ) → ℝ)
    (hG : Continuous (Function.uncurry G)) (K : Set (ComplexVec n)) (C : ℝ)
    (hlip : ∀ y ∈ K, ∀ a b, |G y a - G y b| ≤ C * (‖a - b‖ * (‖a‖ + ‖b‖)))
    (hGZero10 : ∀ y, G y 0 = 0) {u : ℕ → ComplexVec n → ι → ℂ} {v : ComplexVec n → ι → ℂ}
    (hu : ∀ k i, MemLp (fun y => u k y i) 2) (hWitness : ∀ i, MemLp (fun y => v y i) 2)
    (hAdjoinAux : ∀ k, ∀ y ∉ K, u k y = 0) (hVControl : ∀ y ∉ K, v y = 0)
    (hlim : ∀ i, Tendsto (fun k => eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ y, G y (u k y)) atTop (𝓝 (∫ y, G y (v y))) := by
  have hu' : ∀ k, MemLp (u k) 2 := fun k => memLp_pi_iff.2 (hu k)
  have hv' : MemLp v 2 := memLp_pi_iff.2 hWitness
  have hint : ∀ k, Integrable (fun y => G y (u k y)) := fun k =>
    integrable_of_quadratic_lipschitz G hG K C hlip hGZero10 (hu' k) (hAdjoinAux k)
  have hGIntegrable : Integrable (fun y => G y (v y)) := integrable_of_quadratic_lipschitz G hG K C hlip hGZero10 hv' hVControl
  have he : Tendsto (fun k => eLpNorm (u k - v) 2 volume) atTop (𝓝 0) := by
    have hsum : Tendsto (fun k => ∑ i, eLpNorm (fun y => u k y i - v y i) 2 volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => hlim i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      (fun k => ?_)
    calc eLpNorm (u k - v) 2 volume ≤ eLpNorm (fun y => ∑ i, ‖u k y i - v y i‖) 2 volume := by
          refine eLpNorm_mono_real ((hu' k).aestronglyMeasurable.sub hv'.aestronglyMeasurable) (fun y => ?_)
          refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)).2
            (fun i => ?_)
          simpa using Finset.single_le_sum (f := fun i => ‖u k y i - v y i‖)
            (fun i _ => norm_nonneg _) (Finset.mem_univ i)
      _ = eLpNorm (∑ i, fun y : ComplexVec n => ‖u k y i - v y i‖ : ComplexVec n → ℝ) 2 volume := by
          congr 1
          ext y
          rw [Finset.sum_apply]
      _ ≤ ∑ i, eLpNorm (fun y : ComplexVec n => ‖u k y i - v y i‖) 2 volume :=
          eLpNorm_sum_le (f := fun i (y : ComplexVec n) => ‖u k y i - v y i‖) (s := Finset.univ) (by norm_num)
      _ = ∑ i, eLpNorm (fun y => u k y i - v y i) 2 volume :=
          Finset.sum_congr rfl fun i _ =>
            eLpNorm_norm _ ((hu k i).aestronglyMeasurable.sub (hWitness i).aestronglyMeasurable)
  set V := eLpNorm v 2 volume with hVDef
  have hV : V ≠ ⊤ := hv'.eLpNorm_ne_top
  have hbound : ∀ k, eLpNorm ((fun y => G y (u k y)) - fun y => G y (v y)) 1 volume ≤
      ‖C‖ₑ * (eLpNorm (u k - v) 2 volume * (eLpNorm (u k - v) 2 volume + 2 * V)) := by
    intro k
    have hm1 : AEStronglyMeasurable (fun y => ‖u k y - v y‖) volume :=
      ((hu' k).aestronglyMeasurable.sub hv'.aestronglyMeasurable).norm
    have hSumMeas : AEStronglyMeasurable (fun y => ‖u k y‖ + ‖v y‖) volume :=
      (hu' k).aestronglyMeasurable.norm.add hv'.aestronglyMeasurable.norm
    calc eLpNorm ((fun y => G y (u k y)) - fun y => G y (v y)) 1 volume
        ≤ eLpNorm (fun y => C * (‖u k y - v y‖ * (‖u k y‖ + ‖v y‖))) 1 volume :=
          eLpNorm_mono_real ((hint k).aestronglyMeasurable.sub hGIntegrable.aestronglyMeasurable)
            (fun y => pointwise_quadratic_diff_bound2 G K C hlip (hAdjoinAux k) hVControl y)
      _ = ‖C‖ₑ * eLpNorm (fun y => ‖u k y - v y‖ * (‖u k y‖ + ‖v y‖)) 1 volume :=
          eLpNorm_const_smul C (fun y => ‖u k y - v y‖ * (‖u k y‖ + ‖v y‖)) 1 volume
      _ ≤ ‖C‖ₑ * (eLpNorm (fun y => ‖u k y - v y‖) 2 volume *
            eLpNorm (fun y => ‖u k y‖ + ‖v y‖) 2 volume) := by
          gcongr
          have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := 2) (q := 2) (r := 1)
            (μ := volume) (fun a b : ℝ => a * b) 1 continuous_mul hm1 hSumMeas
            (Eventually.of_forall fun y => by simp [nnnorm_mul])
          simpa using h
      _ ≤ ‖C‖ₑ * (eLpNorm (u k - v) 2 volume * (eLpNorm (u k - v) 2 volume + 2 * V)) := by
          rw [show (fun y => ‖u k y - v y‖) = fun y => ‖(u k - v) y‖ from rfl,
            eLpNorm_norm _ ((hu' k).aestronglyMeasurable.sub hv'.aestronglyMeasurable)]
          gcongr
          calc eLpNorm (fun y => ‖u k y‖ + ‖v y‖) 2 volume
              ≤ eLpNorm (fun y => ‖u k y‖) 2 volume + eLpNorm (fun y => ‖v y‖) 2 volume :=
                eLpNorm_add_le (by norm_num)
            _ = eLpNorm (u k - v + v) 2 volume + V := by
                rw [eLpNorm_norm _ (hu' k).aestronglyMeasurable, eLpNorm_norm _ hv'.aestronglyMeasurable,
                  sub_add_cancel]
            _ ≤ eLpNorm (u k - v) 2 volume + V + V := by
                gcongr
                exact eLpNorm_add_le (by norm_num)
            _ = eLpNorm (u k - v) 2 volume + 2 * V := by rw [add_assoc, two_mul]
  refine tendsto_integral_of_L1' _ (Eventually.of_forall hint) ?_
  have h1 : Tendsto (fun k => eLpNorm (u k - v) 2 volume + 2 * V) atTop (𝓝 (0 + 2 * V)) :=
    he.add tendsto_const_nhds
  have hFinite : (0 : ENNReal) + 2 * V ≠ ⊤ := by
    rw [zero_add]
    exact ENNReal.mul_ne_top (by norm_num) hV
  have h2 := ENNReal.Tendsto.mul he (Or.inr hFinite) h1 (Or.inr ENNReal.zero_ne_top)
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (enorm_ne_top : ‖C‖ₑ ≠ ⊤))
  rw [zero_mul, mul_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) hbound

end ArithmeticCore.Hyperbolic2.QuadraticFunctionalContinuity
