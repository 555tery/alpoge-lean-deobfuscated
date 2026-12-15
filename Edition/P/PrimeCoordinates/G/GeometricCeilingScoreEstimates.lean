/- Reading edition
Defines the absolute deviation of the geometric ceiling from the midpoint of its bounds
and proves Lipschitz estimates, continuity, and integrability of the squared score.
-/

module

public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations
public import P.Auxiliary.G.GeometricScaleRounding

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
open BoundedProfile
variable {p : ℕ} [Fact p.Prime] {s t μ : ℝ}

theorem one_lt_prime_cast2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
omit [Fact p.Prime] in
theorem geometricCeil_zero (μ : ℝ) : geometricCeil p 0 μ = 0 := ite_eq_left rfl
omit [Fact p.Prime] in
theorem geometricCeil_of_pos (ht : 0 < t) (μ : ℝ) : geometricCeil p t μ = μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉ := ite_eq_right ht.ne'
theorem geometricCeil_bounds_strict2 (ht : 0 < t) (hμ : 0 < μ) : t ≤ geometricCeil p t μ ∧ geometricCeil p t μ < p * t :=
  geometricCeil_of_pos (p := p) ht μ ▸ GeometricRounding.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ
theorem eq_mul_zpow_of_mem_Ico (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h₁ : t ≤ μ * (p : ℝ) ^ n) (h₂ : μ * (p : ℝ) ^ n < p * t) :
    geometricCeil p t μ = μ * (p : ℝ) ^ n := by
  rw [geometricCeil_of_pos ht, GeometricRounding.unique2 one_lt_prime_cast2 hμ
      (GeometricRounding.mem_hom_iff_intertwines one_lt_prime_cast2 ht hμ) ⟨h₁, h₂⟩]
theorem geometricCeil_eq_scale (ht : 0 < t) (h₁ : t ≤ μ) (h₂ : μ < p * t) : geometricCeil p t μ = μ := by
  simpa using eq_mul_zpow_of_mem_Ico (p := p) ht (ht.trans_le h₁) (n := 0) (by simpa) (by simpa)
theorem geometricCeil_mul_prime_scale (hμ : 0 < μ) (ht : 0 ≤ t) : geometricCeil p t (p * μ) = geometricCeil p t μ := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [geometricCeil_zero, geometricCeil_zero]
  have hp : (0 : ℝ) < p := one_pos.trans one_lt_prime_cast2
  have e : ∀ n : ℤ, p * μ * (p : ℝ) ^ (n - 1) = μ * (p : ℝ) ^ n := fun n => by
    rw [zpow_sub_one₀ hp.ne']; field_simp
  have h := GeometricRounding.mem_hom_iff_intertwines (one_lt_prime_cast2 (p := p)) ht hμ
  rw [geometricCeil_of_pos ht μ, ← e]
  exact eq_mul_zpow_of_mem_Ico ht (mul_pos hp hμ) (e _ ▸ h.1) (e _ ▸ h.2)
theorem geometricCeil_eventually_eq (ht : 0 < t) (hμ : 0 < μ) (h : geometricCeil p t μ ≠ t) :
    ∀ᶠ s in 𝓝 t, geometricCeil p s μ = geometricCeil p t μ := by
  have hw := geometricCeil_bounds_strict2 (p := p) ht hμ
  have h₂ : ∀ᶠ s in 𝓝 t, geometricCeil p t μ < p * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually (lt_mem_nhds hw.2)
  filter_upwards [lt_mem_nhds ht, gt_mem_nhds (lt_of_le_of_ne hw.1 h.symm), h₂] with s hs h₁ h₂
  rw [geometricCeil_of_pos ht] at h₁ h₂ ⊢
  exact eq_mul_zpow_of_mem_Ico hs hμ h₁.le h₂
omit [Fact p.Prime] in
theorem measurable_geometricCeil {f : ℝ → ℝ} (hf : Measurable f) : Measurable fun μ => geometricCeil p (f μ) μ := by
  refine Measurable.ite (hf (measurableSet_singleton 0)) measurable_const (measurable_id.mul ?_)
  exact (measurable_of_countable fun n : ℤ => (p : ℝ) ^ n).comp (((hf.div measurable_id).log.div_const _).ceil)

def pairScore (p : ℕ) (t μ : ℝ) : ℝ := |(p + 1) * t / 2 - geometricCeil p t μ|
omit [Fact p.Prime] in
theorem pair_score_nonneg : 0 ≤ pairScore p t μ := abs_nonneg _
omit [Fact p.Prime] in
theorem pair_score_sq : pairScore p t μ ^ 2 = ((p + 1) * t / 2 - geometricCeil p t μ) ^ 2 := sq_abs _
theorem pair_score_le_half_width (ht : 0 ≤ t) (hμ : 0 < μ) : pairScore p t μ ≤ (p - 1) * t / 2 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [pairScore, geometricCeil_zero]
  have hw := geometricCeil_bounds_strict2 (p := p) ht hμ
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
theorem pair_score_le_midpoint (ht : 0 ≤ t) (hμ : 0 < μ) : pairScore p t μ ≤ (p + 1) / 2 * t :=
  (pair_score_le_half_width ht hμ).trans (by linarith)
theorem pair_score_le_geometric_error (ht : 0 ≤ t) (hμ : 0 < μ) (n : ℤ) : pairScore p t μ ≤ |(p + 1) * t / 2 - μ * (p : ℝ) ^ n| := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact ((pair_score_le_midpoint le_rfl hμ).trans_eq (mul_zero _)).trans (abs_nonneg _)
  have h := pair_score_le_half_width (p := p) ht hμ
  rcases lt_or_ge (μ * (p : ℝ) ^ n) t with h₁ | h₁
  · exact h.trans (le_abs.2 (.inl (by linarith)))
  rcases lt_or_ge (μ * (p : ℝ) ^ n) (p * t) with h₂ | h₂
  · rw [pairScore, eq_mul_zpow_of_mem_Ico ht' hμ h₁ h₂]
  · exact h.trans (le_abs.2 (.inr (by linarith)))
theorem pair_score_le_add_dist (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    pairScore p t μ ≤ pairScore p s μ + (p + 1) / 2 * |t - s| := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [sub_zero, abs_of_nonneg ht]
    linarith [pair_score_le_midpoint (p := p) ht hμ, pair_score_nonneg (p := p) (t := 0) (μ := μ)]
  refine (pair_score_le_geometric_error ht hμ ⌈Real.logb p (s / μ)⌉).trans ?_
  rw [← geometricCeil_of_pos hs, pairScore, ← abs_of_pos (show (0 : ℝ) < (p + 1) / 2 by positivity), ← abs_mul]
  refine le_of_eq_of_le ?_ (abs_add_le _ _)
  congr 1
  ring
theorem abs_sub_pair_score_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |pairScore p t μ - pairScore p s μ| ≤ (p + 1) / 2 * |t - s| := by
  have h₁ := pair_score_le_add_dist (p := p) hs ht hμ
  have h₂ := pair_score_le_add_dist (p := p) ht hs hμ
  rw [abs_sub_comm s t] at h₂
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem abs_sub_pair_score_sq_le (hs : 0 ≤ s) (ht : 0 ≤ t) (hμ : 0 < μ) :
    |pairScore p t μ ^ 2 - pairScore p s μ ^ 2| ≤ ((p + 1) / 2) ^ 2 * ((t + s) * |t - s|) := by
  have h : pairScore p t μ + pairScore p s μ ≤ (p + 1) / 2 * (t + s) := by
    linarith [pair_score_le_midpoint (p := p) ht hμ, pair_score_le_midpoint (p := p) hs hμ]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg pair_score_nonneg pair_score_nonneg)]
  refine (mul_le_mul h (abs_sub_pair_score_le hs ht hμ) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
omit [Fact p.Prime] in
theorem pair_score_scale (hμ : 0 < μ) : pairScore p t μ = μ * pairScore p (t / μ) 1 := by
  have h : geometricCeil p t μ = μ * geometricCeil p (t / μ) 1 := by
    simp only [geometricCeil, div_eq_zero_iff, hμ.ne', or_false, div_one, one_mul]
    split_ifs <;> simp
  rw [pairScore, pairScore, h, ← abs_of_pos hμ, ← abs_mul, abs_of_pos hμ]
  congr 1
  field_simp
theorem continuousOn_pair_score (ht : 0 ≤ t) : ContinuousOn (pairScore p t) (Ioi 0) := by
  have h : ContinuousOn (fun s => pairScore p s 1) (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := (p + 1) / 2) fun x hx y hy => by
      simpa [Real.dist_eq] using abs_sub_pair_score_le (p := p) hy hx one_pos).continuousOn
  refine ContinuousOn.congr (continuousOn_id.mul (h.comp (f := fun μ => t / μ) ?_ ?_)) fun μ hμ => pair_score_scale hμ
  · exact continuousOn_const.div continuousOn_id fun μ hμ => ne_of_gt hμ
  · exact fun μ hμ => div_nonneg ht (le_of_lt hμ)

section Integral
variable {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Ico 1 (p : ℝ))ᶜ = 0)
omit [Fact p.Prime] [IsFiniteMeasure m] in
theorem rounding_integral_eq_score_integral (γ : BoundedProfile (p := p)) : γ.roundingErrorIntegral m = ∫ μ,
    2 * pairScore p (γ.1 μ) μ ^ 2 ∂m := by
  simp only [roundingErrorIntegral, pair_score_sq]
include h
omit [Fact p.Prime] in
theorem integrable_of_bounded_on_Ico {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ Ico (1 : ℝ) p, |f μ| ≤ C) :
    Integrable f m :=
  .of_bound hf.aestronglyMeasurable C ((show ∀ᵐ μ ∂m, μ ∈ Ico (1 : ℝ) p from h).mono hC)
theorem integrable_twice_pair_score_sq (γ : BoundedProfile (p := p)) : Integrable (fun μ => 2 * pairScore p (γ.1 μ) μ ^ 2) m := by
  obtain ⟨C, hC⟩ := γ.2.2
  have hγ : Measurable fun μ => (γ.1 μ : ℝ) := γ.2.1.coe_nnreal_real
  refine (integrable_of_bounded_on_Ico h ?_ (((p + 1) / 2 * C) ^ 2) fun μ hμ => ?_).const_mul 2
  · exact (((hγ.const_mul _).div_const 2).sub (measurable_geometricCeil hγ)).abs.pow_const 2
  · have hle : (γ.1 μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ pair_score_nonneg ((pair_score_le_midpoint (γ.1 μ).2 (one_pos.trans_le hμ.1)).trans ?_) 2
    exact mul_le_mul_of_nonneg_left hle (by positivity)
end Integral

end AuxiliaryTheory.PrimeCoordinates.ProfileRoundingAnalysis
