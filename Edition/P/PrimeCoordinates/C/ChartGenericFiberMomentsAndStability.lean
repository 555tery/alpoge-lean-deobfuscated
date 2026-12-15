/- Reading edition
Computes moments and step bounds for chart generic fibers, bounds their squared norm plus
degree and controls changes when one chart entry is replaced.
-/

module

public import P.PrimeCoordinates.A.AffineChartGenericFiberData
public import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
open MetricCone

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem pointToModel_ne_zero (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem saturatedFamily_degree_nonneg (𝔟 : LocalModels.SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.degree4 := by
  refine le_ciSup_of_le h 0 ?_
  have top : FiniteRankModel.size2 (⊤ : M.Sub (Fin 0)) = 0 := by simp [FiniteRankModel.dim_top]
  have := FiniteRankModel.dim_strictMono.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  simp only [Nat.cast_zero, zero_mul]
  linarith

theorem saturatedFiltration_degree_nonneg (c : LocalModels.SaturatedFiltration M) : 0 ≤ c.degree4 :=
    integral_nonneg fun a => saturatedFamily_degree_nonneg _ (c.deg a)

theorem isIntegerStep_zero : LocalModels.IsIntegerStep (0 : M.F) 0 := by
  refine ⟨fun a => ?_, Filtration2.step_const_of_le (by norm_num), Filtration2.step_const_of_lt (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  simp only [Filtration2.zero_step, h₀]

variable [Infinite K] (hM : M.mass2 = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem filtration_score_and_fiber_identities (D : LocalModels.Data2 M k) : D.filtrationScore (D.h hM) =
    (D.h hM).genericInner (D.h hM) ∧ ∀ p ≠ 0,
    LocalModels.IsIntegerStep ((D.h hM).eval2 p) D.degree2 ∧ ((D.h hM).eval2 p).mean2 = ∑ v, (D.z v).mean2 ∧
      norm2 ((D.h hM).eval2 p) ^ 2 = (D.h hM).genericInner (D.h hM) :=
  ⟨D.filtrationScore_supportFiltration, fun _ hp => ⟨D.supportFiltration_eval_boundedBy hp,
      D.supportFiltration_degree_eq_sum hp, (D.supportFiltration.generic_self_eq_fiber_norm_sq hp).symm⟩⟩

abbrev inducedGrading : LocalModels.SaturatedFiltration M := (chartData3 c hc U).h hM

theorem chart_fiber_firstMoment (s : K) : ((inducedGrading hM hc U).eval2 (s, 1)).mean2 = ∑ v, val (U v) := by
  refine (((filtration_score_and_fiber_identities hM (chartData3 c hc U)).2 _ (pointToModel_ne_zero s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => Filtration2.degree_indicator (U v)

theorem chart_fiber_norm_sq (s : K) : norm2 ((inducedGrading hM hc U).eval2 (s, 1)) ^ 2 =
    (inducedGrading hM hc U).genericInner (inducedGrading hM hc U) :=
  ((filtration_score_and_fiber_identities hM (chartData3 c hc U)).2 _ (pointToModel_ne_zero s)).2.2

theorem chart_fiber_step_zero (s : K) : ((inducedGrading hM hc U).eval2 (s, 1)).step 0 = ⊤ := by
  let D₀ : LocalModels.Data2 M k := { chartData3 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => isIntegerStep_zero }
  have top : ((D₀.h hM).eval2 (s, 1)).step (-(D₀.degree2 : ℝ)) = ⊤ :=
    ((filtration_score_and_fiber_identities hM D₀).2 _ (pointToModel_ne_zero s)).1.2.1
  have degree2 : D₀.degree2 = 0 := Finset.sum_const_zero
  rw [degree2, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine LocalModels.SaturatedFamily.eval_mono (LocalModels.support_step_mono D₀ (chartData3 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (Filtration2.indicator2 (U v)).step a
  rw [Filtration2.zero_step, Filtration2.step_indicator]
  split_ifs <;> simp

theorem chart_fiber_step_eq_bot_of_card_lt (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((inducedGrading hM hc U).eval2 (s, 1)).step a = ⊥ := by
  have hPairRelation : LocalModels.IsIntegerStep ((inducedGrading hM hc U).eval2 (s, 1)) (chartData3 c hc U).degree2 :=
    ((filtration_score_and_fiber_identities hM (chartData3 c hc U)).2 _ (pointToModel_ne_zero s)).1
  have degree2 : (chartData3 c hc U).degree2 = k := by simp [LocalModels.Data2.degree2, chartData3]
  rw [degree2] at hPairRelation
  rw [hPairRelation.1, eq_bot_iff, ← hPairRelation.2.2]
  refine Filtration2.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem chart_fiber_norm_sq_add_degree_le (s : K) : norm2 ((inducedGrading hM hc U).eval2 (s, 1)) ^ 2 + (inducedGrading hM hc U).degree4 ≤
    ∑ v, pairing2 (Filtration2.indicator2 (U v)) ((inducedGrading hM hc U).eval2 (c v, 1)) := by
  have deg : (chartData3 c hc U).filtrationScore (inducedGrading hM hc U) = (inducedGrading hM hc U).genericInner
      (inducedGrading hM hc U) :=
    (filtration_score_and_fiber_identities hM (chartData3 c hc U)).1
  rw [chart_fiber_norm_sq, ← deg, LocalModels.Data2.filtrationScore, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [chartData3, chartMatrix_coe] using
    (LocalModels.truncated_local_pairing_bounds (chartMatrix_det_ne_zero2 (c v)) (inducedGrading hM hc U)
        (Filtration2.indicator2 (U v)) 1 (isIntegerStep_indicator (U v))).2

theorem dist_chart_fiber_update_bot_le_one (v : Fin k) (s : K) :
    dist ((inducedGrading hM hc U).eval2 (s, 1)) ((inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1)) ≤ 1 := by
  refine (LocalModels.dist_supportFiltration_eval_le (chartData3 c hc U) (chartData3 c hc (Function.update U v ⊥)) rfl _
      (pointToModel_ne_zero s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [chartData3, Function.update_of_ne hw]) (by simp)]
  simpa [chartData3, Filtration2.indicator_bot, norm2] using norm_from_zero_bool_indicator_le_one (L := M.Sub Unit) hM (U v)

theorem chart_fiber_update_bot_eq_erase {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (inducedGrading hM hc (Function.update U v ⊥)).eval2 (s, 1) =
      (inducedGrading hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).eval2 (s, 1) := by
  have := LocalModels.support_genericFiber_reindex_translate (chartData3 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (chartData3 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [chartData3]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [chartData3, Filtration2.indicator_bot]

theorem dist_chart_fibers_le_two_of_agree_off {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((inducedGrading hM hc U).eval2 (s, 1)) ((inducedGrading hM hc' U').eval2 (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := dist_chart_fiber_update_bot_le_one hM hc U v s
  have h₂ := dist_chart_fiber_update_bot_le_one hM hc' U' v s
  have hCSuccAbove : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have hUSuccAbove : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [chart_fiber_update_bot_eq_erase] at h₁ h₂
  simp only [hCSuccAbove, hUSuccAbove] at h₂
  linarith [dist_triangle_right ((inducedGrading hM hc U).eval2 (s, 1)) ((inducedGrading hM hc' U').eval2 (s, 1))
    ((inducedGrading hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).eval2 (s, 1))]

end AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling
