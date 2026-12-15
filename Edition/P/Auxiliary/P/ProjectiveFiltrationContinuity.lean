/- Reading edition
Extends continuous inequalities from generated projective filtrations to arbitrary ones
and proves continuity of local pairings and generic fibers using Lipschitz bounds.
-/

module

public import P.Auxiliary.A.ApproximableLocalPairingRegularity

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace ValuedLattice
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

namespace GeneratedLocalPairing

theorem le_of_le_on_generated_pairs {F G : ProjectiveFiltration Λ M → ProjectiveFiltration Λ M →
    ℝ} (hF : Continuous fun p : ProjectiveFiltration Λ M × ProjectiveFiltration Λ M => F p.1 p.2)
    (hG : Continuous fun p : ProjectiveFiltration Λ M × ProjectiveFiltration Λ M => G p.1 p.2)
    (h : ∀ f (c c' : SaturatedFiltration M), F (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) ≤
        G (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f)) (ξ η : ProjectiveFiltration Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', hCurveSpec, hTangentSpec⟩ := ProjectiveFiltration.exists_analytic_tangent_curve ξ η (half_pos hε) 0
  exact ⟨(c.generatedFiltration Λ f, c'.generatedFiltration Λ f), h f c c', (max_le hCurveSpec hTangentSpec).trans_lt (half_lt_self hε)⟩

theorem le_of_le_on_generated {F G : ProjectiveFiltration Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : SaturatedFiltration M), F (c.generatedFiltration Λ f) ≤ G (c.generatedFiltration Λ f)) (ξ :
        ProjectiveFiltration Λ M) : F ξ ≤ G ξ :=
  le_of_le_on_generated_pairs (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F)

theorem local_pairing_zero_left : ProjectiveFiltration.localPairing s (0 : M.F) ξ =
    0 := by simp [ProjectiveFiltration.localPairing, Filtration2.integratedDegree, ApproximableFamily.extension_zero]

theorem local_pairing_sub_le_norm_mul_dist : ProjectiveFiltration.localPairing s z ξ -
    ProjectiveFiltration.localPairing s z η ≤ norm2 z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, ProjectiveFiltration.localPairing s (z.truncate2 A) ξ - ProjectiveFiltration.localPairing s
      (z.truncate2 A) η ≤ dist (z.truncate2 A) 0 * dist ξ η := fun A =>
    le_of_le_on_generated_pairs (F := fun ξ η => ProjectiveFiltration.localPairing s (z.truncate2 A) ξ -
        ProjectiveFiltration.localPairing s (z.truncate2 A) η)
      (G := fun ξ η => dist (z.truncate2 A) 0 * dist ξ η)
      (((continuous_localPairing_truncate s z A).comp continuous_fst).sub ((continuous_localPairing_truncate s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [local_pairing_zero_left, sub_zero] using local_pairing_mixed_sub_le c c' f s (z.truncate2 A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendsto_localPairing_truncate ξ s z).sub (tendsto_localPairing_truncate η s z))
    ((z.tendsto_truncate.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuous_localPairing : Continuous (ProjectiveFiltration.localPairing s z : ProjectiveFiltration Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (norm2 z) fun ξ η => sub_le_iff_le_add'.1 (local_pairing_sub_le_norm_mul_dist ξ η s z)).continuous

theorem continuous_genericFiber : Continuous fun ξ : ProjectiveFiltration Λ M => ξ.eval2 s :=
  (LipschitzWith.mk_one fun ξ η => ProjectiveFiltration.dist_genericFiber_le ξ η s).continuous

end GeneratedLocalPairing
end LocalModels
end AuxiliaryTheory
