/- Reading edition
Expresses the expectation of an integrable real random variable as the integral of its
upper tail probability minus the indicator of negative thresholds.
-/

module

public import Mathlib

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory

private def centeredStep (s b : ℝ) : ℝ := (if b ≤ s then 1 else 0) - if b < 0 then 1 else 0

private theorem signed_tail_eq_indicator_sub (s : ℝ) : centeredStep s = fun b => (Icc 0 s).indicator 1 b - (Ioo s 0).indicator 1 b := by
  funext b
  simp only [centeredStep, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem abs_signed_tail_eq_indicator_add (s b : ℝ) : |centeredStep s b| = (Icc 0 s).indicator 1 b + (Ioo s 0).indicator 1 b := by
  simp only [centeredStep, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁ : b ≤ s <;> by_cases h₂ : b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]

private theorem integrable_indicator_one_Icc (a b : ℝ) : Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

private theorem integrable_indicator_one_Ioo (a b : ℝ) : Integrable ((Ioo a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo

private theorem integral_centered_step (s : ℝ) : ∫ b, centeredStep s b = s := by
  rw [signed_tail_eq_indicator_sub, integral_sub (integrable_indicator_one_Icc _ _) (integrable_indicator_one_Ioo _ _),
      integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signed_tail (s : ℝ) : ∫ b, |centeredStep s b| = |s| := by
  simp only [abs_signed_tail_eq_indicator_add]
  rw [integral_add (integrable_indicator_one_Icc _ _) (integrable_indicator_one_Ioo _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_centered_step_prod (hX : Measurable X) (int : Integrable X μ) :
    Integrable (fun q : Ω × ℝ => centeredStep (X q.1) q.2) (μ.prod volume) := by
  have hJointMeasurable : Measurable fun q : Ω × ℝ => centeredStep (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hJointMeasurable.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [signed_tail_eq_indicator_sub]
    exact (integrable_indicator_one_Icc _ _).sub (integrable_indicator_one_Ioo _ _)
  · simpa only [Real.norm_eq_abs, integral_abs_signed_tail] using int.abs

private theorem tail_sub_eq_integral_signed_tail (hX : Measurable X) (b : ℝ) :
    μ.real {ω | b ≤ X ω} - (if b < 0 then 1 else 0) = ∫ ω, centeredStep (X ω) b ∂μ := by
  have hm : MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e : (fun ω => if b ≤ X ω then (1 : ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [centeredStep]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]

theorem integrable_centered_tail (hX : Measurable X) (int : Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0 := by
  simp only [tail_sub_eq_integral_signed_tail hX]
  exact (integrable_centered_step_prod hX int).integral_prod_right

theorem integral_centered_tail_eq_expectation (hX : Measurable X) (int : Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω} - if b < 0 then (1 : ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [tail_sub_eq_integral_signed_tail hX]
  rw [← integral_integral_swap (integrable_centered_step_prod hX int)]
  simp only [integral_centered_step]

end AuxiliaryTheory
