/- Reading edition
Bounds pairings against localized admissible test functions by window integrals and uses
these estimates to show that the image of the reciprocal function x⁻¹ is equivalent to X.
-/

module

public import P.PrimeCoordinates.E.ExtremalFiltrationSpectralData

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration.Spec
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantFiltrationPair a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem lo_le_p_mul_lo : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem inv_admissible : IsAdmissibleExtension S.n fun x => x⁻¹ :=
  .of_ae_bounds measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem crossPairing_le_window_integral {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : IsAdmissibleExtension S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    crossPairing X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have htPos : 0 < t := hlo.trans_le ht.1
  have hz := S.inv_admissible hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp htPos).le]
  have hr := (admissible_threshold_step (n := S.n) (p := p) t).smul c
  have hScaledLeInv : (fun x => c * exists_power_series_correction p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [exists_power_series_correction, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [EquivariantFiltrationPair.smul_smul2, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp htPos)).ne',
      EquivariantFiltrationPair.one_smul3] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqv_symm (S.J.eqv_smul c (admissible_threshold_step t) hr (.of_forall fun _ => rfl))) (eqv_refl X)
  have hC := S.J.sum_certificate_of_ae_add hr (hz.sub2 hr hScaledLeInv) hz (.of_forall fun x => by ring)
  have h := crossPairing_le_half_diff_add hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.pairing2 (hz.sub2 hr hScaledLeInv) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.sub2 hr hScaledLeInv).integrable_mul_comp hψ) (hψ.integrable2.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [exists_power_series_correction, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' htPos.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem inv_image_le : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.inv_admissible hlo
  refine le_of_crossPairing_bound (S.base hz) (sub_nonpos.1 (nonpos_of_local_linear_bound (lo_le_p_mul_lo hlo) one_pos S.supp
    (fun ψ => crossPairing X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.crossPairing_le_window_integral hlo ht hψ hs) hz))
  have hs := S.J.sum_certificate_of_ae_add hφ hψ hχ (.of_forall h)
  have h₁ := crossPairing_subadd_right hs X (S.J.I fun x => x⁻¹)
  have h₂ := pairing_sum_eq_add hs (S.base hφ) (S.base hψ)
  have h₃ := pairing_sum_eq_add hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem step_function_pairing_lower_bound {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : Compatible3 X W) (h :
    Compatible3 (S.J.I (exists_power_series_correction p s)) W) :
    s * pairing4 X W ≤ pairing4 (S.J.I (exists_power_series_correction p s)) W := by
  have := (S.lower s hs).pairing_mono (compatible_smul_left hX _) h
  rwa [pairing_smul_left, Real.coe_toNNReal _ h0] at this

theorem pairing_diff_le_window_integral {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ :
    IsAdmissibleExtension S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.inv_admissible hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.step_function_pairing_lower_bound hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat
      (admissible_threshold_step _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.pairing2 (admissible_threshold_step _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((admissible_threshold_step (n := S.n) (p := p) (t - δ)).integrable_mul_comp hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.pairing2 hz hψ, ← integral_sub i₁ (hz.integrable_mul_comp hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.integrable_mul_comp hψ)) (hψ.integrable2.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [exists_power_series_correction, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem inv_image_eqv : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.inv_admissible hlo
  have a₁ : IsAdmissibleExtension S.n fun _ => 1 := .const zero_le_one
  have h₁ := nonpos_of_local_linear_bound (lo_le_p_mul_lo hlo) (half_pos hlo) S.supp
    (fun ψ => pairing4 X (S.J.I ψ) - pairing4 (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.sum_certificate_of_ae_add hφ hψ hχ (.of_forall h)
      have h₂ := pairing_sum_eq_add hs (S.base hφ) (S.base hψ)
      have h₃ := pairing_sum_eq_add hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.pairing_diff_le_window_integral hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.inv_image_le hlo
  have hImageInO : ∀ {ψ}, IsAdmissibleExtension S.n ψ → Compatible3 O (S.J.I ψ) := fun hψ =>
      hO.compatible_right_of_sum (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.pairing4 (S.J.compat hz a₁) (hImageInO a₁)
  have h₃ := S.step_function_pairing_lower_bound (half_pos hlo).le ((half_le_self hlo.le).trans (lo_le_p_mul_lo hlo))
      (sum_certificate_compatible_right hO)
    (hImageInO (admissible_threshold_step _)).symm
  have h₄ : Eqv (S.J.I (exists_power_series_correction p (lo / 2))) (S.J.I fun _ => 1) :=
      S.J.torsion_eq_iff_mod_eq a₁ (admissible_threshold_step _) (S.supp.mono fun x hx => by
    rw [exists_power_series_correction, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [pairing_congr_eqv h₄ (eqv_refl O), pairing_comm2 (S.J.I _) O] at h₃
  have h₅ : pairing4 X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.pairing4 hO.1 (compatible_refl O)
  have h₇ := eqv_zero_of_pairing_self_nonpos (hImageInO hz) (by linarith [hO.1.compat_pairing_nonneg])
  exact sum_certificate_unique (sum_certificate_zero_smul_right (compatible_refl _)) (sum_certificate_congr_eqv hO
      (eqv_refl _) h₇ (eqv_refl _))

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration.Spec
