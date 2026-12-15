/- Reading edition
Bounds the pair value of a boosted selection configuration from above and below, using a
Gaussian exponent Ξ²σ²/2 − Ξb, a floor-based copy count, and eventual estimates along the
hyperfilter.
-/

module

public import P.Auxiliary.I.InsertionCompatibilityBounds
public import P.Auxiliary.C.CanonicalConfigGaussianLimits
public import P.Auxiliary.G.GaussianExponentialMaxIntegrals

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BoostedLimit

section scaledGermValuation
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : Compatibility A} (n : ℕ) {h : ℝ}

theorem stack_value_sub_log_le_selection_value (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (stackedSystem (1 + h) c n).eval3 F - (1 + h + 7 * c.radius2) * Real.log (n + 1) -
      n * (pair2 (1 + h) (Compatibility.basis2 A) c).eval3 F ≤
    (pair2 1 ((selectionConfig c n 1 h).up (-(selectionConfig c n 1 h).auxiliary_structure_of_components F))
        (Compatibility.basis2 A)).eval3 F := by
  have h2 := insertion_value_le F c n zero_le_one hh hc
  have h3 := stacked_pair_le_insertion_pair F c n zero_le_one hh hc le_rfl
  rw [pair_up_value_eq_add, stackedSystem]
  linarith

theorem selection_scaled_value_le_stack_bound (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (pair2 1 ((selectionConfig c n 1 h).up (-(selectionConfig c n 1 h).auxiliary_structure_of_components F))
        (c.scale_transfer_props (h / (1 + h)))).eval3 F ≤
      (n + h / (1 + h)) * (pair2 (1 + h) (Compatibility.basis2 A) c).eval3 F +
      (pair2 (1 + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F / (1 + h) - (stackedSystem (1 + h) c n).eval3 F +
      (1 + 7 * (1 + h / (1 + h)) * c.radius2) * Real.log (n + 1) := by
  have h1 := pair_value_le_base_add_self F 1 (insertion_pair_tensor_ne_zero c n hc exists_identity_tensor_ne_zero 1 (δ :=
      1) (h := h)) exists_identity_tensor_ne_zero
    (insertion_pair_tensor_ne_zero c n hc exists_identity_tensor_ne_zero 0)
  have h3 := stacked_pair_le_insertion_pair F c n zero_le_one hh hc le_rfl
  have h4 := insertion_scaled_pair_le F c n one_pos hh hc le_rfl
  rw [pair_base_base_value_zero F zero_le_one] at h1
  rw [pair_up_value_eq_add, stackedSystem]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (pair2 (1 + h) (Compatibility.basis2 A) c).eval3 F
  set P₀ := (pair2 (1 + h) (Compatibility.basis2 A) (c.scale_transfer_props 0)).eval3 F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.radius2 * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.radius2 * ν := by
    field_simp
    ring
  linarith
end scaledGermValuation

def gaussianExponent (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def discriminant_estimates_le_bound (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (gaussianExponent σ b Ξ) / Ξ⌋₊

theorem gaussian_exponent_tendsto_atTop {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (gaussianExponent σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [gaussianExponent]
  ring

theorem count_succ_div_exp_tendsto_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((discriminant_estimates_le_bound σ b Ξ : ℝ) + 1) / Real.exp (gaussianExponent σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (gaussian_exponent_tendsto_atTop hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (discriminant_estimates_le_bound σ b Ξ : ℝ) ≤ Real.exp (gaussianExponent σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem exponent_sub_log_le_log_count (σ b : ℝ) {Ξ : ℕ} (hXiPos2 : 0 < Ξ) : gaussianExponent σ b Ξ - Real.log Ξ ≤
    Real.log (discriminant_estimates_le_bound σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (gaussianExponent σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {b ε : ℝ}

abbrev scaledCanonicalConfig (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (ε : ℝ) (Ξ j : ℕ) :
    Compatibility (CMFieldProperties2 I j) :=
  (canonicalConfig I j x).scale_transfer_props ((1 + ε) * Ξ)

theorem boosted_config_eq_selection_up (Ξ j : ℕ) : boostedConfig F I x b ε Ξ j =
    (selectionConfig (scaledCanonicalConfig I x ε Ξ j) (discriminant_estimates_le_bound (quantileNorm I x) b Ξ) 1 ε).up
    (-(selectionConfig (scaledCanonicalConfig I x ε Ξ j) (discriminant_estimates_le_bound
        (quantileNorm I x) b Ξ) 1 ε).auxiliary_structure_of_components F) := by
  rw [scaledCanonicalConfig, mul_comm]
  rfl

theorem scaled_config_radius_tendsto_zero (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j =>
    (scaledCanonicalConfig I x ε Ξ j).radius2) hyperUltrafilter (𝓝 0) :=
  (tendsto_scaled_canonical_radius_zero I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.PositivelyHomogeneous) (hx : x.IsAdapted2) (hσ : 0 < quantileNorm I x) (hWitness :
    GaussianMomentLimits F I x) (hε : 0 < ε)
include hF hx hσ hWitness hε

theorem eventually_stack_value_lower_bound {ϑ : ℝ} (h0 : 0 < ϑ) (hTheta13 : ϑ < 1 - gaussianTail (quantileNorm I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
      (1 + ε) * (Real.log (discriminant_estimates_le_bound (quantileNorm I x) b Ξ + 1) + discriminant_estimates_le_bound
          (quantileNorm I x) b Ξ * (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) + Real.log ϑ) ≤
        (stackedSystem (1 + ε) (scaledCanonicalConfig I x ε Ξ j) (discriminant_estimates_le_bound (quantileNorm I x) b Ξ)).eval3 F := by
  have hl : 0 < 1 + ε := by positivity
  have hLim := count_succ_div_exp_tendsto_zero hσ b
  have hlim := (tendsto_gaussian_exp_max_sub_exp (quantileNorm I x) b).sub hLim
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt hTheta13, hLim.eventually_le_const one_pos] with Ξ h1 h2
  have hT := tendsto_bool_shift_ex_gaussian hF hx hWitness hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, hNSpec⟩ := exists_stack_limit_inequality F hyperUltrafilter (eventually_nonempty_balanced_words I) hl
      (scaled_config_radius_tendsto_zero hε.le Ξ)
    (tendsto_scaled_pair_ex_gaussian hF hx hWitness hl Ξ.cast_nonneg) hT (discriminant_estimates_le_bound (quantileNorm I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * quantileNorm I x ^ 2 / 2) = Real.exp (gaussianExponent (quantileNorm I x) b Ξ) := by
    rw [← Real.exp_add, gaussianExponent, neg_add_eq_sub]
  have hLimBound := stack_limit_lower_bound_of_ineq (ge_of_tendsto' hT fun _ => WeightedTensor.ex_nonneg F _ _)
      (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) hNSpec
  rw [hQ] at hLimBound
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hLimBound
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have hTNe : (stackedSystem (1 + ε) (scaledCanonicalConfig I x ε Ξ j) (discriminant_estimates_le_bound
      (quantileNorm I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [WeightedTensor.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [ex_eq_exp_value F hTNe] at hj
  have hLogLe := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at hLogLe

theorem eventually_boosted_pair_value_ge {ϑ m : ℝ} (h0 : 0 < ϑ) (hTheta13 : ϑ < 1 - gaussianTail (quantileNorm I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ), m ≤ (pair2 1 (boostedConfig F I x b ε Ξ j)
        (Compatibility.basis2 _)).eval3 F := by
  filter_upwards [eventually_stack_value_lower_bound hF hx hσ hWitness hε h0 hTheta13] with Ξ hXiPos2
  set n := discriminant_estimates_le_bound (quantileNorm I x) b Ξ
  have hP := tendsto_scaled_pair_value_gaussian hF hx hWitness (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * quantileNorm I x ^ 2 / 2
  have hlim := (((((scaled_config_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [hXiPos2, eventually_nonempty_balanced_words I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := stack_value_sub_log_le_selection_value F n hε.le (c := scaledCanonicalConfig I x ε Ξ j) (exists_canonical_config_T_ne_zero x)
  rw [boosted_config_eq_selection_up]
  linarith

theorem exists_boosted_scaled_value_upper_bound : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (hyperUltrafilter : Filter ℕ),
    (pair2 1 (boostedConfig F I x b ε Ξ j) ((canonicalConfig I j x).scale_transfer_props (ε * Ξ))).eval3 F ≤
        ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, hTheta13⟩ := exists_between (sub_pos.2 (gaussian_tail_prob_lt_one hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [eventually_stack_value_lower_bound hF hx hσ hWitness hε h0 hTheta13, eventually_gt_atTop 0] with Ξ hXiPos2 hpos
  have hν := mul_le_mul_of_nonneg_left (exponent_sub_log_le_log_count (quantileNorm I x) b hpos) hε.le
  rw [gaussianExponent] at hν
  set n := discriminant_estimates_le_bound (quantileNorm I x) b Ξ
  have hP := tendsto_scaled_pair_value_gaussian hF hx hWitness hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * quantileNorm I x ^ 2 / 2
  have hP₀ := tendsto_scaled_pair_value_gaussian hF hx hWitness hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((scaled_config_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [hXiPos2, eventually_nonempty_balanced_words I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := selection_scaled_value_le_stack_bound F n hε.le (c := scaledCanonicalConfig I x ε Ξ j) (exists_canonical_config_T_ne_zero x)
  have hEpsEq : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [scale_scale, scale_scale, hEpsEq, zero_mul] at h4
  rw [mul_zero] at h3
  rw [boosted_config_eq_selection_up]
  linarith

end AuxiliaryTheory.PlanarValuation.BoostedLimit
