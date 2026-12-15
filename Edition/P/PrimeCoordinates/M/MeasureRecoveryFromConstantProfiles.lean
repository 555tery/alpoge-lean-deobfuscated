/- Reading edition
Expands constant profile rounding integrals using weighted measures and recovers their
tail differences to prove that equal rounding tests determine the original measures.
-/

module

public import P.PrimeCoordinates.G.GeometricCeilingScoreEstimates
import P.Auxiliary.P.PositivePartMomentsDetermineMeasure

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
open BoundedProfile

section FiniteMeasures
variable {q : ℝ} {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν']
theorem tail_sub_of_quadratic_pos_integrals (hν : Integrable (fun a => a) ν) (hν' : Integrable (fun a => a) ν') {α β γ : ℝ}
    (e : ∀ l ∈ Icc 1 q, ∫ a, max (a - l) 0 ∂ν - ∫ a, max (a - l) 0 ∂ν' = α * l ^ 2 + β * l + γ) {b : ℝ}
    (hb : b ∈ Ioc 1 q) : ν.real (Ici b) - ν'.real (Ici b) = -(2 * α * b + β) := by
  have lim : Tendsto (fun ξ : ℝ => α * ξ⁻¹ - (2 * α * b + β)) atTop (𝓝 (α * 0 - (2 * α * b + β))) :=
    (tendsto_inv_atTop_zero.const_mul α).sub_const _
  rw [mul_zero, zero_sub] at lim
  refine tendsto_nhds_unique ((PositivePartMoments.tendsto_scaled_positivePart_diff hν b).sub
      (PositivePartMoments.tendsto_scaled_positivePart_diff hν' b)) (lim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually (gt_mem_nhds (sub_pos.2 hb.1))] with ξ hξ h
  have h₁ := e b ⟨hb.1.le, hb.2⟩
  have h₂ := e (b - ξ⁻¹) ⟨by linarith, by linarith [hb.2, inv_pos.2 hξ]⟩
  have h₃ : ξ * ξ⁻¹ = 1 := mul_inv_cancel₀ hξ.ne'
  linear_combination ξ * h₁ - ξ * h₂ - (α * ξ⁻¹ - (2 * α * b + β)) * h₃
omit [IsFiniteMeasure ν] in
theorem tail_eq_univ_of_le_one (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : b ≤ 1) : ν.real (Ici b) = ν.real univ :=
  measureReal_congr ((show ∀ᵐ a ∂ν, a ∈ Ico 1 q from h).mono fun _ ha => eq_true (hb.trans ha.1))
omit [IsFiniteMeasure ν] in
theorem tail_eq_zero_of_ge_upper (h : ν (Ico 1 q)ᶜ = 0) {b : ℝ} (hb : q ≤ b) : ν.real (Ici b) = 0 := by
  have sub : Ici b ⊆ (Ico 1 q)ᶜ := fun a ha ha' => (hb.trans ha).not_gt ha'.2
  rw [measureReal_def, measure_mono_null sub h, ENNReal.toReal_zero]
theorem measure_eq_add_volume_of_tail_eq (hq : 1 ≤ q) (h : ν (Ico 1 q)ᶜ = 0) (h' : ν' (Ico 1 q)ᶜ = 0) (c : ℝ≥0)
    (e : ∀ b ∈ Icc 1 q, ν.real (Ici b) = ν'.real (Ici b) + c * (q - b)) :
    ν = ν' + c • volume.restrict (Ico 1 q) := by
  refine Measure.ext_of_Ici _ _ fun b => (measureReal_eq_measureReal_iff).1 ?_
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply measurableSet_Ici, inter_comm,
    Ico_inter_Ici, Real.volume_real_Ico]
  rcases le_total b 1 with hb | hb
  · rw [tail_eq_univ_of_le_one h hb, tail_eq_univ_of_le_one h' hb, ← tail_eq_univ_of_le_one h le_rfl, ← tail_eq_univ_of_le_one h' le_rfl,
      e 1 ⟨le_rfl, hq⟩, max_eq_left hb, max_eq_left (sub_nonneg.2 hq)]
  rw [max_eq_right hb]
  rcases le_total b q with hb' | hb'
  · rw [e b ⟨hb, hb'⟩, max_eq_left (sub_nonneg.2 hb')]
  · rw [tail_eq_zero_of_ge_upper h hb', tail_eq_zero_of_ge_upper h' hb', max_eq_right (sub_nonpos.2 hb'), mul_zero, add_zero]
end FiniteMeasures

def wt (m : Measure ℝ) : Measure ℝ := m.withDensity fun a => ENNReal.ofReal a

variable {p : ℕ} {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
  (h : m (Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Ico 1 (p : ℝ))ᶜ = 0)
include h
omit [IsFiniteMeasure m] in
theorem wt_compl_Ico_eq_zero : wt m (Ico 1 (p : ℝ))ᶜ = 0 := withDensity_absolutelyContinuous _ _ h
theorem integrable_id_of_Ico_support : Integrable (fun a => a) m :=
  integrable_of_bounded_on_Ico h measurable_id p fun _ ha => (abs_of_pos (one_pos.trans_le ha.1)).trans_le ha.2.le
theorem isFiniteMeasure_wt : IsFiniteMeasure (wt m) := isFiniteMeasure_withDensity_ofReal (integrable_id_of_Ico_support h).2
omit [IsFiniteMeasure m] in
theorem integral_wt (f : ℝ → ℝ) : ∫ a, f a ∂wt m = ∫ a, a * f a ∂m := by
  rw [wt, integral_withDensity_eq_integral_toReal_smul ENNReal.measurable_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
  simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.1), smul_eq_mul]
omit [IsFiniteMeasure m] in
theorem integral_inv_wt : ∫ a, a⁻¹ ∂wt m = m.real univ := by
  rw [integral_wt h, ← mul_one (m.real univ), ← smul_eq_mul, ← integral_const]
  exact integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha =>
    mul_inv_cancel₀ (one_pos.trans_le ha.1).ne')
omit [IsFiniteMeasure m] in
theorem wt_withDensity_inv : (wt m).withDensity (fun a => (ENNReal.ofReal a)⁻¹) = m :=
  withDensity_inv_same ENNReal.measurable_ofReal
    ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun _ ha => (ENNReal.ofReal_pos.2 (one_pos.trans_le ha.1)).ne')
    (.of_forall fun _ => ENNReal.ofReal_ne_top)
theorem integrable_inv_of_Ico_support : Integrable (fun a => a⁻¹) m :=
  integrable_of_bounded_on_Ico h measurable_inv 1 fun _ ha =>
    (abs_of_pos (inv_pos.2 (one_pos.trans_le ha.1))).trans_le (inv_le_one_of_one_le₀ ha.1)

variable [Fact p.Prime]
omit h in
theorem pair_score_sq_eq_sub_pos_part {l μ : ℝ} (hl : l ∈ Icc (1 : ℝ) p) (hμ : μ ∈ Ico (1 : ℝ) p) :
    pairScore p l μ ^ 2 = ((p + 1) * l / 2 - p * μ) ^ 2 - (p + 1) * (p - 1) * (μ * max (μ - l) 0) := by
  have hp : (1 : ℝ) < p := one_lt_prime_cast2
  have hl₀ : 0 < l := one_pos.trans_le hl.1
  rw [pair_score_sq]
  rcases le_or_gt l μ with hle | hlt
  · rw [geometricCeil_eq_scale hl₀ hle (by nlinarith [hμ.2, hl.1]), max_eq_left (sub_nonneg.2 hle)]
    ring
  · rw [← geometricCeil_mul_prime_scale (one_pos.trans_le hμ.1) hl₀.le,
      geometricCeil_eq_scale hl₀ (by nlinarith [hμ.1, hl.2]) (by nlinarith), max_eq_right (sub_nonpos.2 hlt.le)]
    ring
theorem const_rounding_integral_expansion {l : ℝ≥0} (hl : (l : ℝ) ∈ Icc (1 : ℝ) p) : (const (p := p) l).roundingErrorIntegral m =
    (p + 1) ^ 2 / 2 * m.real univ * l ^ 2 - 2 * (p + 1) * p * (wt m).real univ * l + 2 * p ^ 2 * ∫ a, a ∂wt m -
      2 * (p + 1) * (p - 1) * ∫ a, max (a - l) 0 ∂wt m := by
  have := isFiniteMeasure_wt h
  have i₁ := integrable_inv_of_Ico_support (wt_compl_Ico_eq_zero h)
  have i₂ := integrable_id_of_Ico_support (wt_compl_Ico_eq_zero h)
  have i₃ : Integrable (fun a : ℝ => max (a - l) 0) (wt m) :=
    (i₂.sub (integrable_const _)).sup (integrable_const 0)
  have e : ∫ a, ((p + 1) ^ 2 / 2 * l ^ 2 * a⁻¹ - 2 * (p + 1) * p * l + 2 * p ^ 2 * a -
      2 * (p + 1) * (p - 1) * max (a - l) 0 : ℝ) ∂wt m = (const (p := p) l).roundingErrorIntegral m := by
    rw [integral_wt h, rounding_integral_eq_score_integral]
    refine integral_congr_ae ((show ∀ᵐ a ∂m, a ∈ Ico (1 : ℝ) p from h).mono fun a ha => ?_)
    have ha₀ : a ≠ 0 := (one_pos.trans_le ha.1).ne'
    change _ = 2 * pairScore p l a ^ 2
    rw [pair_score_sq_eq_sub_pos_part hl ha]
    field_simp
    ring
  rw [← e, integral_sub, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_inv_wt h, smul_eq_mul]
  · ring
  exacts [i₁.const_mul _, integrable_const _, (i₁.const_mul _).sub (integrable_const _), i₂.const_mul _,
    ((i₁.const_mul _).sub (integrable_const _)).add (i₂.const_mul _), i₃.const_mul _]

include h'
variable (e : ∀ l : ℝ≥0, 0 < l → (const (p := p) l).roundingErrorIntegral m = (const (p := p) l).roundingErrorIntegral m')
include e
theorem wt_tail_eq_of_const_tests {b : ℝ} (hb : b ∈ Icc (1 : ℝ) p) : (wt m).real (Ici b) =
    (wt m').real (Ici b) + (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) * (p - b) := by
  have := isFiniteMeasure_wt h
  have := isFiniteMeasure_wt h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 one_lt_prime_cast2
  have key := fun b hb => tail_sub_of_quadratic_pos_integrals (q := p) (b := b) (integrable_id_of_Ico_support
      (wt_compl_Ico_eq_zero h)) (integrable_id_of_Ico_support (wt_compl_Ico_eq_zero h'))
    (α := (p + 1) * (m.real univ - m'.real univ) / (4 * (p - 1)))
    (β := -(p * ((wt m).real univ - (wt m').real univ) / (p - 1)))
    (γ := p ^ 2 * (∫ a, a ∂wt m - ∫ a, a ∂wt m') / ((p + 1) * (p - 1))) (fun l hl => by
      lift l to ℝ≥0 using zero_le_one.trans hl.1
      have h₁ := e l (NNReal.coe_pos.1 (one_pos.trans_le hl.1))
      rw [const_rounding_integral_expansion h hl, const_rounding_integral_expansion h' hl] at h₁
      field_simp
      linear_combination -2 * h₁) hb
  have h₁ := key p ⟨one_lt_prime_cast2, le_rfl⟩
  rw [tail_eq_zero_of_ge_upper (wt_compl_Ico_eq_zero h) le_rfl, tail_eq_zero_of_ge_upper (wt_compl_Ico_eq_zero h') le_rfl] at h₁
  have h₂ : (wt m).real univ - (wt m').real univ = (p + 1) * (m.real univ - m'.real univ) / 2 := by
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    field_simp at h₁
    exact mul_left_cancel₀ hp₀ (by linear_combination -h₁ / 4)
  rcases hb.1.eq_or_lt with rfl | hb₁
  · rw [tail_eq_univ_of_le_one (wt_compl_Ico_eq_zero h) le_rfl, tail_eq_univ_of_le_one (wt_compl_Ico_eq_zero h') le_rfl,
      div_mul_eq_mul_div,
      mul_div_mul_right _ _ hp.ne', ← h₂, add_sub_cancel]
  · have h₃ := key b ⟨hb₁, hb.2⟩
    rw [h₂] at h₃
    rw [← sub_eq_iff_eq_add', h₃]
    field_simp
    ring
theorem measure_eq_of_tests_of_mass_le (hle : m'.real univ ≤ m.real univ) : m = m' := by
  have := isFiniteMeasure_wt h
  have := isFiniteMeasure_wt h'
  have hp : (0 : ℝ) < p - 1 := sub_pos.2 one_lt_prime_cast2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = (p + 1) * (m.real univ - m'.real univ) / (2 * (p - 1)) :=
    ⟨⟨_, div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hle)) (by positivity)⟩, rfl⟩
  have hν := measure_eq_add_volume_of_tail_eq (one_lt_prime_cast2 (p := p)).le (wt_compl_Ico_eq_zero h)
      (wt_compl_Ico_eq_zero h') c fun b hb => hc ▸ wt_tail_eq_of_const_tests h h' e hb
  have hL : volume.restrict (Ico (1 : ℝ) p) (Ico 1 (p : ℝ))ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
  have hIntegralInvEqLog : ∫ a in Ico (1 : ℝ) p, a⁻¹ = Real.log p := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le one_lt_prime_cast2.le, integral_inv, div_one]
    rw [uIcc_of_le one_lt_prime_cast2.le]
    exact fun h₀ => zero_lt_one.not_ge h₀.1
  have hΔ : m.real univ = m'.real univ + c * Real.log p := by
    rw [← integral_inv_wt h, hν,
      integral_add_measure (integrable_inv_of_Ico_support (wt_compl_Ico_eq_zero h'))
          (integrable_inv_of_Ico_support hL).smul_measure_nnreal, integral_inv_wt h',
      integral_smul_nnreal_measure, hIntegralInvEqLog, NNReal.smul_def, smul_eq_mul]
  have hlt := Real.lt_log_one_add_of_pos hp
  rw [add_sub_cancel, div_lt_iff₀ (by linarith)] at hlt
  have hc₀ : c = 0 := by
    by_contra hNonzero
    have hpos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hNonzero)
    rw [eq_div_iff (by positivity), hΔ] at hc
    nlinarith [mul_lt_mul_of_pos_left hlt hpos]
  rw [hc₀, zero_smul, add_zero] at hν
  rw [← wt_withDensity_inv h, hν, wt_withDensity_inv h']

theorem measure_eq_of_const_profile_tests : m = m' :=
  (le_total (m'.real univ) (m.real univ)).elim (measure_eq_of_tests_of_mass_le h h' e)
    fun hle => (measure_eq_of_tests_of_mass_le h' h (fun l hl => (e l hl).symm) hle).symm

end AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
