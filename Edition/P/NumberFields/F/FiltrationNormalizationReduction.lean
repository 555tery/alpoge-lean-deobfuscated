/- Reading edition
Derives uniform frame bounds from normalized estimates by passing fixed measures and norms
through arbitrarily accurate controlled approximations of filtrations.
-/

import P.NumberFields.W.WittFrameTransportAndLabelSymmetry
import P.Auxiliary.F.FiltrationJointMeasureMarginals
import P.CoordinateModels.P.PullbackOfBlockFiltrationLaws

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

namespace GaussianLimitsOfFrameTransport

private theorem tendsto_measure_real_ici_sub_inv_succ (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ)
      (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem measure_eq_of_controlled_approx {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {G :
    Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : Filtration2 L, x.extendedGroupLaw = G ∧ ControlledApprox x y δ) : y.extendedGroupLaw = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine Filtration2.extendedGroupLaw_eq_of_tail y fun a => le_antisymm ?_ ?_
  · rw [← Filtration2.distribution_Ici]
    refine ge_of_tendsto' (tendsto_measure_real_ici_sub_inv_succ y.extendedGroupLaw a) fun k => ?_
    obtain ⟨x, hx, controlled_approx_of_same_point⟩ := h _ (pos k)
    rw [← hx, Filtration2.distribution_Ici, Filtration2.distribution_Ici]
    exact Filtration2.val_mono (controlled_approx_of_same_point.1 a)
  · refine ge_of_tendsto' (tendsto_measure_real_ici_sub_inv_succ G a) fun k => ?_
    obtain ⟨x, hx, controlled_approx_of_same_point⟩ := h _ (pos k)
    rw [← hx, Filtration2.distribution_Ici]
    exact Filtration2.val_mono (controlled_approx_of_same_point.2 a)

private theorem norm_eq_of_controlled_approx {L : Type} [CompleteValuedLattice L] {y : Filtration2 L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : Filtration2 L, norm2 x = s ∧ ControlledApprox x y δ) : norm2 y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(mass2 L) + 1 := by positivity
  obtain ⟨x, hx, controlled_approx_of_same_point⟩ := h (ε / (√(mass2 L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(mass2 L) + 1) * √(mass2 L) :=
    Filtration2.dist_le_of_le_translate (div_pos hε root).le (fun a => controlled_approx_of_same_point.1 a) fun a =>
        controlled_approx_of_same_point.2 a
  have small : ε / (√(mass2 L) + 1) * √(mass2 L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (mass2 L)]
  rw [Real.dist_eq, ← hx, MetricCone.norm2, MetricCone.norm2]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem is_frame_one2 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame2 (1 : Matrix σ σ (ResidueClosureWittVectors p)) := by
  have importedIteratedJumpAckermannBound : (fun α l => ((1 : Matrix σ σ (ResidueClosureWittVectors p)) α l).coeff 0) = fun α =>
      Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold IsFrame2
  rw [importedIteratedJumpAckermannBound]
  exact (Pi.basisFun (PrimeCoordinates.PrimeFieldClosure p) σ).linearIndependent

end GaussianLimitsOfFrameTransport

open GaussianLimitsOfFrameTransport in
theorem gaussian_limits_of_frame_transport : GaussianLimitsOfFrameTransport := by
  intro _ p _ _ W n ζ ξ κ _ _ hex hStepAux hStepError A σ _ _ _ Z w a hFibreInterp hw
  classical
  obtain ⟨E, hE, hErrorProperty⟩ := hStepError (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) hFibreInterp hw
    fun _ => is_frame_one2
  have base := hStepAux.base E a hE
  have controlled_approx_of_same_point : ∀ δ > 0, ∃ x : W.M.F, (x.extendedGroupLaw = (ζ E a).extendedGroupLaw ∧ norm2 x = norm2 (ζ E a)) ∧
      ControlledApprox x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := hErrorProperty δ hδ
    refine ⟨mapFilt hΦ (ζ E a), ⟨FiniteRankModel.isoTransfer_preserves_total _ _ _, CoordinateModels.norm_map_filtration _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold CoordinateModels.MatchedGenerated at hn ⊢
  rw [measure_eq_of_controlled_approx fun δ hδ => (controlled_approx_of_same_point δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    norm_eq_of_controlled_approx fun δ hδ => (controlled_approx_of_same_point δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
