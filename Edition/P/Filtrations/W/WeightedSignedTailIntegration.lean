/- Reading edition
Expresses signed tails as differences of interval indicators and integrates weighted
centered tails to recover the integral of a product.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.Pairing2

def cut2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem signedStep_eq_indicator_sub3 (s : ℝ) : cut2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [cut2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_signedStep3 (s a : ℝ) : |cut2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [cut2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_indicator_Ioc2 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_indicator_Ioc2 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

theorem integrable_pos_part_sub (s : ℝ) : Integrable (cut2 s) := by
  rw [signedStep_eq_indicator_sub3]; exact (integrable_indicator_Ioc2 _ _).sub (integrable_indicator_Ioc2 _ _)

theorem integral_signedStep3 (s : ℝ) : ∫ a, cut2 s a = s := by
  rw [signedStep_eq_indicator_sub3, integral_sub (integrable_indicator_Ioc2 _ _) (integrable_indicator_Ioc2 _ _),
      integral_indicator_Ioc2, integral_indicator_Ioc2, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_signedStep3 (s : ℝ) : ∫ a, |cut2 s a| = |s| := by
  simp only [abs_signedStep3]
  rw [integral_add (integrable_indicator_Ioc2 _ _) (integrable_indicator_Ioc2 _ _), integral_indicator_Ioc2,
      integral_indicator_Ioc2, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

section Weighted
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {f g : Ω → ℝ}

omit [SFinite μ] in
private theorem integrable_mul_signed_tail_prod (hf : Measurable f) (hg : Measurable g) (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable (fun q : Ω × ℝ => g q.1 * cut2 (f q.1) q.2) (μ.prod volume) := by
  have hMeasurable : Measurable fun q : Ω × ℝ => g q.1 * cut2 (f q.1) q.2 := by
    refine Measurable.mul (by fun_prop) (Measurable.sub ?_ ?_)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff hMeasurable.aestronglyMeasurable).2
    ⟨.of_forall fun ω => (integrable_pos_part_sub (f ω)).const_mul (g ω), ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, integral_abs_signedStep3]
  simpa only [abs_mul] using int.abs

omit [SFinite μ] in
private theorem integral_mul_indicator_sub (hf : Measurable f) (hg : Integrable g μ) (a : ℝ) :
    (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - (if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * cut2 (f ω) a ∂μ := by
  have int : Integrable (fun ω => g ω * (if a ≤ f ω then 1 else 0)) μ :=
    (hg.indicator (measurableSet_le (f := fun _ => a) measurable_const hf)).congr
      (.of_forall fun p => by simp [indicator])
  split_ifs with h
  · rw [← integral_sub int hg]
    exact integral_congr_ae (.of_forall fun p => by simp [cut2, h, mul_sub])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [cut2, h])

theorem integrable_centered_inner_step (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    Integrable fun a => (∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0 := by
  simp only [integral_mul_indicator_sub hf hg']
  exact (integrable_mul_signed_tail_prod hf hg int).integral_prod_right

theorem integral_centered_inner_step (hf : Measurable f) (hg : Measurable g) (hg' : Integrable g μ)
    (int : Integrable (fun ω => g ω * f ω) μ) :
    ∫ a, ((∫ ω, g ω * (if a ≤ f ω then 1 else 0) ∂μ) - if a ≤ 0 then ∫ ω, g ω ∂μ else 0) = ∫ ω, g ω * f ω ∂μ := by
  simp only [integral_mul_indicator_sub hf hg']
  rw [← integral_integral_swap (integrable_mul_signed_tail_prod hf hg int)]
  simp only [integral_const_mul, integral_signedStep3]
end Weighted

theorem integral_split_centered_at_zero {u : ℝ → ℝ} {t : ℝ} (int : Integrable fun a => u a - if a ≤ 0 then t else 0) :
    (∫ a in Ioi (0 : ℝ), u a) + ∫ a in Iic (0 : ℝ), (u a - t) = ∫ a, (u a - if a ≤ 0 then t else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

end AuxiliaryTheory.Filtration2.Pairing2
