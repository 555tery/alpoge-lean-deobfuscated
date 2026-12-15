/- Reading edition
Collects asymptotic facts for depth data and scales λ, converting normalisations between
log u and J, and proves limits of norms and distances, truncation membership, and
continuity and Lipschitz bounds for the limit pairing.
-/

module

public import P.Auxiliary.F.FiniteAndInfiniteStageFactorSelection
public import P.Auxiliary.L.LocalLawsAndBoxCouplings

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

theorem Place2.withinBounds.tendsto_log_div_J {R : GrowthScale} {𝔭 : Place2} (h : 𝔭.withinBounds R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_log_div.1

theorem Place2.withinBounds.eventually_log_pos {R : GrowthScale} {𝔭 : Place2} (h : 𝔭.withinBounds R) :
    ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem tendsto_lam_atTop2 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_lambda_atTop).mono_left R.hU

theorem eventually_one_le_lam_and_J : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_lam_atTop2.eventually_ge_atTop 1).and (R.tendsto_scale_atTop.eventually_ge_atTop 1)

theorem tendsto_div_lam_sq_J {𝔭 : Place2} (h : 𝔭.withinBounds R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendsto_log_div_J.mul hf).congr' ?_
  filter_upwards [h.eventually_log_pos, S.eventually_one_le_lam_and_J] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendsto_div_lam_sq_log {𝔭 : Place2} (h : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendsto_log_div_J hd.ne').congr' ?_
  filter_upwards [h.eventually_log_pos, S.eventually_one_le_lam_and_J] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem DegreeCompatible.tendsto_norm_div_lam {x : S.X} {y} (h : S.DegreeCompatible y x.1) :
    Tendsto (fun i => MetricCone.norm2 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (norm2 x)) := (DegreeCompatible.tendsto_scaled_norm h).1

theorem DegreeCompatible.tendsto_dist_div_lam {x z : S.X} {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := DegreeCompatible.tendsto_dist_ultraproduct h h'

theorem exists_rep_integer_step {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.exists_integerStep_rep_ht_eq_D (a := c) (x := x) (boundedStepSet.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem truncate_mem (a : ℝ≥0) (x : S.X) : S.truncate2 a x ∈ S.boundedStepPoints (2 * a) := S.truncate_mem_boundedStepSet a x.1 x.2

namespace CATZeroModel.BoxEstimates
variable {v : S.CATZeroModel} (h : v.BoxEstimates)
include h

theorem pairing_zero_left (p : v.B) : v.busemannSlope 0 p = 0 := by
  simpa [GramCone.zero_smul'] using h.busemann_smul_shift 0 0 p

theorem pairing_sub_le (x y : S.X) (p q : v.B) :
    v.busemannSlope x p - v.busemannSlope y q ≤ dist x y * dist p (v.ν 0) + norm2 y * dist p q := by
  have h₁ := h.abs_pairing_sub_le_of_volume_zero x y p (v.ν 0)
  have h₂ := h.abs_pairing_sub_le_of_volume_zero y 0 p q
  rw [h.slopeAtBase, h.slopeAtBase] at h₁
  rw [h.pairing_zero_left, h.pairing_zero_left] at h₂
  rw [norm2]
  linarith

theorem tendsto_pairing2 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.busemannSlope (x a) (p a)) l (𝓝 (v.busemannSlope x₀ p₀)) := by
  have hDistX := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (hDistX.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (norm2 x₀))
  have low := (hDistX.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.busemannSlope x₀ p₀))
    (by simpa using up.const_add (v.busemannSlope x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.pairing_sub_le x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), norm2] at this
    linarith
  · linarith [h.pairing_sub_le (x a) x₀ (p a) p₀]

theorem continuous_proj : Continuous v.ν :=
  (LipschitzWith.mk_one h.dist_le3).continuous

theorem tendsto_pairing_truncate (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.busemannSlope (S.truncate2 a y) (v.ν (ξ • S.truncate2 a z))) atTop (𝓝 (v.busemannSlope y (v.ν (ξ • z)))) :=
  h.tendsto_pairing2 (S.tendsto_truncate2 y) ((h.continuous_proj.tendsto _).comp
    ((GramCone.continuous_smul3.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendsto_truncate2 z))))
end CATZeroModel.BoxEstimates
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
