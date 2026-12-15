/- Reading edition
Uses Frobenius scaling of support filtrations to bound projective filtration scores by
Gram pairings and the squared support norm by its own score.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationScoreInequalities

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace FiltrationScoreEstimates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : Data2 M k) (Λ : FrobeniusData K)
variable {nd : Fin k → OnePoint K}

theorem exists_smul_chartRow_of_vanishing {v : Fin k} {s : OnePoint K} (h : D.ratio_scalar_descends v (point2 s) =
    0) : ∃ c : K, D.g v 0 = c • chartMatrix s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [Data2.ratio_scalar_descends, point2, chartMatrix] using h
    · simp [chartMatrix]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [chartMatrix]
    · simpa [Data2.ratio_scalar_descends, point2, chartMatrix, eq_neg_iff_add_eq_zero, add_comm] using h

theorem nodes_injective_of_vanishing (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := exists_smul_chartRow_of_vanishing D (hg v)
  obtain ⟨c', hc'⟩ := exists_smul_chartRow_of_vanishing D (hg w)
  refine D.pairwise_first_rows_independent ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem chartMatrix_up_one_row_zero (s : OnePoint K) (a : Fin 2) : chartMatrix (Λ.up 1 s) 0 a = Λ.φ (chartMatrix s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [chartMatrix, FrobeniusData.up]

def scaledSupportData (inj : Function.Injective nd) (f : ℕ) : Data2 M k :=
  chartData ((frobeniusRoot_injective Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.ratio_scalar_descends v (point2 (nd v)) = 0)

include hg in
theorem genericFiber_scaledSupportData (f : ℕ) (s : OnePoint K) :
    (scaledSupportData D Λ inj f).supportFiltration.eval2 (point2 (Λ.exists_root_of_pow_eq f s)) =
        Λ.Q f • D.supportFiltration.eval2 (point2 s) := by
  induction f with
  | zero =>
    have := support_genericFiber_reindex_translate (scaledSupportData D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [scaledSupportData, chartData] using exists_smul_chartRow_of_vanishing D (hg v))
      (fun v => by simp [scaledSupportData, chartData, Q_zero]) (fun w hw => absurd ⟨w, rfl⟩ hw) (point2 s) 1 one_ne_zero
    simpa [Q_zero] using this.symm
  | succ f ih =>
    rw [eval_frobeniusLift Λ (scaledSupportData D Λ inj f) (scaledSupportData D Λ inj (f + 1))
      (fun v a => (congrArg (chartMatrix · 0 a) (Λ.up_one_down_succ f (nd v)).symm).trans (chartMatrix_up_one_row_zero Λ _ a))
      (fun v => (congrArg (· • D.z v) (Q_succ Λ f)).trans (mul_smul _ _ _)) _ (pointToModel_ne_zero _),
      ← Λ.pointToModel_up_one, Λ.up_one_down_succ, ih, Q_succ, mul_smul]

include hg in
theorem generated_scaledSupportFiltration (f : ℕ) : (scaledSupportData D Λ inj f).supportFiltration.generatedFiltration Λ f =
    Λ.Q f • D.supportFiltration.generatedFiltration Λ 0 :=
  ProjectiveFiltration.ext_genericFiber _ _ fun s => by
    rw [SaturatedFiltration.genericFiber_generatedFiltration, genericFiber_scaledSupportData D Λ inj hg,
        ProjectiveFiltration.eval_smul_of_ne_zero, SaturatedFiltration.genericFiber_generatedFiltration, Λ.down_zero]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : PointEnumeration N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem stageScore_eq_scaledScore_div (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c =
    (scaledSupportData D Λ hN.inj f).filtrationScore c / Λ.Q f := by
  rw [generatedScoreLowerBound, hN.sum_eq_sum_enum, Data2.filtrationScore, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [SaturatedFiltration.localPairing_generatedFiltration, ← hz, ← c.localPairing_eq_truncated
      ((scaledSupportData D Λ hN.inj f).det v) ((scaledSupportData D Λ hN.inj f).int v)]
  rfl

include hg

theorem stageScore_le_support_gram (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c ≤
    pairing2 (c.generatedFiltration Λ f) (D.supportFiltration.generatedFiltration Λ 0) := by
  rw [stageScore_eq_scaledScore_div D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.qpow_pos f)), ← inner_smul_right2,
    ← generated_scaledSupportFiltration D Λ hN.inj hg, SaturatedFiltration.gram_generatedFiltration]
  exact Data2.filtrationScore_le_genericInner _ c

theorem filtrationScore_le_support_gram {ξ : ProjectiveFiltration Λ M} (h : ξ.HasFiniteDegree2) :
    ProjectiveFiltration.filtrationScore N z ξ ≤ pairing2 ξ (D.supportFiltration.generatedFiltration Λ 0) := by
  obtain ⟨f, c, low, lim, hTendsto, le⟩ := exists_generated_score_approx N z h
  exact le_of_tendsto_of_tendsto' hTendsto ((continuous_inner2.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (stageScore_le_support_gram D Λ hg hN hz _ _)

theorem support_norm_sq_le_filtrationScore : norm2 (D.supportFiltration.generatedFiltration Λ 0) ^ 2 ≤
    ProjectiveFiltration.filtrationScore N z (D.supportFiltration.generatedFiltration Λ 0) := by
  have e : D.supportFiltration.generatedFiltration Λ 0 = (scaledSupportData D Λ hN.inj 0).supportFiltration.generatedFiltration Λ 0 := by
    rw [generated_scaledSupportFiltration D Λ hN.inj hg, Q_zero, one_smul]
  rw [e, ← inner_self, SaturatedFiltration.gram_generatedFiltration, ← Data2.filtrationScore_supportFiltration]
  simpa [stageScore_eq_scaledScore_div D Λ hN hz, Q_zero] using generatedScoreLowerBound_le_score (Λ :=
      Λ) N z 0 (scaledSupportData D Λ hN.inj 0).supportFiltration

end FiltrationScoreEstimates
end LocalModels
end AuxiliaryTheory
