/- Reading edition
Proves convergence of rescaled truncations and extends a local pairing inequality from
generated filtrations to arbitrary projective filtrations by approximation.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationLimitsAndFrobenius
public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
namespace ProjectiveFiltrationLimits
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (Λ : FrobeniusData K)

def component2 (f : ℕ) (x : TriBits M) : TriBits M := (Λ.Q f)⁻¹ • normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x)

theorem smul_rvFiltration (f : ℕ) (x : TriBits M) : Λ.Q f • component2 Λ f x = normalizeTrunc (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [component2, ← mul_smul, mul_inv_cancel₀ (Λ.qpow_pos f).ne', one_smul]

theorem dist_rvFiltration_le (f : ℕ) (x : TriBits M) : dist (component2 Λ f x) x ≤ √M.mass2 / Λ.Q f + dist (x.truncate2 f) x := by
  have Q := (Λ.qpow_pos f).ne'
  have clip : (Λ.Q f • x).truncate2 (f * Λ.q ^ f : ℕ) = Λ.Q f • x.truncate2 f := by
    rw [← Filtration2.truncate_smul Q, FrobeniusData.Q, Nat.cast_mul, mul_comm]
  have round := Filtration2.dist_discretize_le (θ := 0) one_pos (Λ.Q f • x.truncate2 f)
  refine (dist_triangle _ (x.truncate2 f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.qpow_pos f)), ← MetricCone.dist_smul_smul, smul_rvFiltration, normalizeTrunc, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem tendsto_rescaled_truncation (hq : 1 < Λ.q) (x : TriBits M) : Tendsto (component2 Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [FrobeniusData.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((Filtration2.tendsto_truncate x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (dist_rvFiltration_le Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.mass2).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M)

def map_mem2 (f : ℕ) : ProjectiveFiltration Λ M := (Λ.Q f)⁻¹ • (scaledSupportData Λ N z f).supportFiltration.generatedFiltration Λ f

theorem generic_fiber_rescaled_generated (f : ℕ) (s : OnePoint K) : (map_mem2 Λ N z f).eval2 s = rescaledSupportFiber Λ N z s f := by
  rw [map_mem2, ProjectiveFiltration.eval_smul_of_ne_zero, SaturatedFiltration.genericFiber_generatedFiltration, rescaledSupportFiber]

theorem rescaled_generated_satisfies_condition (f : ℕ) : ProjectiveFiltration.IsSupportingFiltration N (fun v =>
    component2 Λ f (z v)) (map_mem2 Λ N z f) := by
  classical
  refine LocalModels.ProjectiveFiltrationLimits.descend_filtration_condition f ?_
  have e : Λ.Q f • ProjectiveFiltration.iterateFrobenius2^[f] (map_mem2 Λ N z f) =
      (scaledSupportData Λ N z f).supportFiltration.generatedFiltration Λ 0 :=
      ProjectiveFiltration.ext_genericFiber _ _ fun s => by
    rw [ProjectiveFiltration.eval_smul_of_ne_zero, LocalModels.ProjectiveFiltrationLimits.genericFiber_iterate_frobenius,
        generic_fiber_rescaled_generated, rescaledSupportFiber, ← mul_smul, mul_inv_cancel₀ (Λ.qpow_pos f).ne', one_smul,
      Λ.down_up2, SaturatedFiltration.genericFiber_generatedFiltration, Λ.down_zero]
  rw [e]
  refine Data2.supportFiltration_supports_score _ Λ _ _ (fun v =>
      ((N.image (Λ.exists_root_of_pow_eq f)).equivFin.symm v).1) (fun v => ⟨fun hForward => ?_, ?_⟩)
    (fun v => (chart_first_coord_eq_zero_iff _ _).2 rfl) fun v => (smul_rvFiltration ..).symm
  · exact ⟨(N.image (Λ.exists_root_of_pow_eq f)).equivFin ⟨v, hForward⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem eval_neg_point_eq_eval_point (c : SaturatedFiltration M) (s : OnePoint K) : c.eval2 (kernelVector
    (chartMatrix s)) = c.eval2 (point2 s) := by
  rcases kernelVector_chartMatrix_eq_or_neg s with e | e
  · rw [e]
  · refine Filtration2.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).eval_smul_of_ne_zero _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem scaled_data_adapted_outside {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (scaledSupportData Λ N z f).IsAdapted (kernelVector (chartMatrix (Λ.exists_root_of_pow_eq f s))) := by
  classical
  have off : (scaledSupportData Λ N z f).IsAdapted (point2 (Λ.exists_root_of_pow_eq f s)) := ⟨pointToModel_ne_zero _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.exists_root_of_pow_eq f)).equivFin.symm v).2
    exact LocalModels.ProjectiveFiltrationLimits.frobeniusRoot_injective f (e.trans ((chart_first_coord_eq_zero_iff _ _).1 h)) ▸ hw⟩
  rcases kernelVector_chartMatrix_eq_or_neg (Λ.exists_root_of_pow_eq f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data2.ratio_scalar_descends, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem gram_div_le_local_pairing_generated (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ :
    (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : SaturatedFiltration M) :
    pairing2 (map_mem2 Λ N z f) (c.generatedFiltration Λ f) / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ •
        rescaledSupportFiber Λ N z s f) (c.generatedFiltration Λ f) := by
  classical
  have card : (N.image (Λ.exists_root_of_pow_eq f)).card = N.card := Finset.card_image_of_injective N
      (LocalModels.ProjectiveFiltrationLimits.frobeniusRoot_injective f)
  have hCardEstimate := degree_div_le_eval (scaledSupportData Λ N z f) (by convert card ▸ h2) (by rw [det_chartMatrix]; exact one_ne_zero)
    (scaled_data_adapted_outside Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [eval_neg_point_eq_eval_point] at hCardEstimate
  rw [map_mem2, inner_smul_left2, SaturatedFiltration.gram_generatedFiltration,
      SaturatedFiltration.localPairing_generatedFiltration, rescaledSupportFiber, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.qpow_pos f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hCardEstimate (Λ.Q f).coe_nonneg

theorem exists_generated_approximation (η : ProjectiveFiltration Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ →
    SaturatedFiltration M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).generatedFiltration Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ controlled_approx_of_same_point _ using fun n : ℕ => η.exists_analytic_tangent_curve η
      (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (controlled_approx_of_same_point n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem gram_div_le_local_pairing_limit {h : ProjectiveFiltration Λ M} (hh : Tendsto (map_mem2 Λ N z) atTop (𝓝 h))
    (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : TriBits M} (hx : Tendsto (rescaledSupportFiber Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : ProjectiveFiltration Λ M) : pairing2 h η / ξ ≤ ProjectiveFiltration.localPairing s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_generated_approximation Λ η
  have component2 : Tendsto (fun n => ξ⁻¹ • rescaledSupportFiber Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × TriBits M => p.1 • p.2) (MetricCone.continuous_smul2.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((LocalModels.ProjectiveFiltrationLimits.tendsto_scaled_inner
      (hh.comp hf) hc).div_const _) (LocalModels.ProjectiveFiltrationLimits.tendsto_localPairing s component2 hc)
    fun n => gram_div_le_local_pairing_generated Λ N z h2 hs hξ h0 (f n) (c n)

end ProjectiveFiltrationLimits
end AuxiliaryTheory.PrimeCoordinates
