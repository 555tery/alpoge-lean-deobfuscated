/- Reading edition
Proves that an integrable random variable has expectation equal to the Lebesgue integral
of its upper tail probability minus the indicator of negative levels, via a signed
indicator kernel and Fubini.
-/

module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory

private def centeredStep (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem signed_tail_eq_indicator_sub (s : ℝ) :
    centeredStep s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b; simp only [centeredStep, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; grind
private theorem abs_signed_tail_eq_indicator_add (s b : ℝ) :
    |centeredStep s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [centeredStep, indicator_apply, mem_Icc, mem_Ioo, Pi.one_apply]; split_ifs <;> norm_num <;> grind
private theorem integrable_indicator_one_Icc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := by
  exact continuous_one.integrableOn_Icc.integrable_indicator measurableSet_Icc
private theorem integrable_indicator_one_Ioo (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) := by
  exact (continuous_one.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo
private theorem integral_centered_step (s : ℝ) : ∫ b, centeredStep s b = s := by
  rw [signed_tail_eq_indicator_sub, integral_sub (integrable_indicator_one_Icc 0 s) (integrable_indicator_one_Ioo s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub, max_zero_sub_eq_self]
private theorem integral_abs_signed_tail (s : ℝ) : ∫ b, |centeredStep s b| = |s| := by
  simp only [abs_signed_tail_eq_indicator_add]
  rw [integral_add (integrable_indicator_one_Icc 0 s) (integrable_indicator_one_Ioo s 0),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Ioo,
    Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_centered_step_prod (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => centeredStep (X q.1) q.2) (μ.prod volume) := by
  have hm : Measurable fun q : Ω × ℝ => centeredStep (X q.1) q.2 :=
    (Measurable.ite (measurableSet_le measurable_snd (hX.comp measurable_fst)) measurable_const
      measurable_const).sub
      (Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const
        measurable_const)
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · show Integrable (centeredStep (X ω)); rw [signed_tail_eq_indicator_sub]; exact (integrable_indicator_one_Icc _ _).sub (integrable_indicator_one_Ioo _ _)
  · simpa only [Real.norm_eq_abs, integral_abs_signed_tail] using int.abs
private theorem tail_sub_eq_integral_signed_tail (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, centeredStep (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have h1 : Integrable (fun ω => if b ≤ X ω then (1 : ℝ) else 0) μ :=
    ((integrable_const (1 : ℝ)).indicator hm).congr (.of_forall fun ω => by simp [indicator_apply])
  simp only [centeredStep, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul,
    ← integral_indicator_one hm]
  simp [indicator_apply]
theorem integrable_centered_tail (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simpa only [tail_sub_eq_integral_signed_tail hX] using (integrable_centered_step_prod hX int).integral_prod_right
theorem integral_centered_tail_eq_expectation (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [tail_sub_eq_integral_signed_tail hX]
  rw [← integral_integral_swap (f := fun ω b => centeredStep (X ω) b) (integrable_centered_step_prod hX int)]
  simp only [integral_centered_step]
end AuxiliaryTheory
