/- Reading edition
Duplicate edition proving vanishing of local heights at extreme subspaces, an integral
formula for the pairing, and a centered norm bound for interval clipping, assembled into
the clip estimate.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3
import P.Auxiliary.M.MidShiftSplitOfIntegerFiltrations
import P.Auxiliary.F.FiltrationTruncationGeometry

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace IntervalClipEstimate

theorem localHeight_bot (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) : A.B.localHeight q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (A : LocalExpansionData) (q : Nat.Primes) {n : A.X q} (hn : (A.bracket2 q).volume3 n = 0) :
    A.B.localHeight q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 q).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem b_eq_integral_localHeight (A : LocalExpansionData) (q : Nat.Primes) {y : A.M.F} (hy : (Set.range y.step).Finite)
    {n : A.X q}
    (hn : (A.bracket2 q).volume3 n = 0) : (A.bracket2 q).b y n = ∫ c, A.B.localHeight q (y.step c) n := by
  simp only [(A.bracket2 q).busemann_eq_integral y hy n hn, ArithmeticModel2.localHeight, A.B.embeddingEq]

theorem combined_const (A : LocalExpansionData) (a c : ℝ) (k : ℝ≥0) :
    EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k (Filtration2.const c : A.M.F) = Filtration2.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer, Filtration2.step_const, Filtration2.step_const, Filtration2.step_const]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [ite_eq_left ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [ite_eq_right (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem centered_norm_interval_clip_le (A : LocalExpansionData) (a : ℝ) (k : ℝ≥0) (y : A.M.F) :
    norm2 (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k y).center2 ≤ norm2 y.center2 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have center : dist y (Filtration2.const (Filtration2.mean2 y)) = norm2 y.center2 := by
    have e := Filtration2.dist_const_sq hm y (Filtration2.mean2 y)
    rw [sub_self, zero_pow two_ne_zero, add_zero] at e
    exact (pow_left_inj₀ dist_nonneg (normOf_nonneg _) two_ne_zero).1 e
  calc norm2 (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k y).center2
      ≤ dist (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k y) (Filtration2.const
          (max (min (Filtration2.mean2 y) a) (Filtration2.mean2 y + -(k : ℝ)))) :=
        Filtration2.normOf_truncation_le_dist_const hm _ _
    _ = dist (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k y) (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k (Filtration2.const (Filtration2.mean2 y) : A.M.F)) := by
        rw [combined_const]
    _ ≤ dist y (Filtration2.const (Filtration2.mean2 y)) := EffectiveMixedShimuraModelForm.UnitIntervalModel.dist_outer_le _ _
    _ = norm2 y.center2 := center

end IntervalClipEstimate

open IntervalClipEstimate in
theorem interval_clip_estimate_holds (split : JoinMeetEstimates.IntervalRemovalIntegralIdentity) : IntervalFiltrationValueBound := by
  intro A q n y R L a hn hfin hPointEq hL
  have finite_parameters_for_polynomials : A.isFiniteBasic (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) :=
      hfin.of_step_range_subset EffectiveMixedShimuraModelForm.UnitIntervalModel.steps_from_outer
  have hSplitSum := split A y R hPointEq a L (fun S => A.indexWeight S) A.deg_bot A.deg_top
  have hSplitQSum := split A y R hPointEq a L (fun S => A.B.localHeight q S n) (localHeight_bot A q n) (localHeight_top_of_volume_zero A q hn)
  have hStepSumNonpos : ∑ i ∈ Finset.Ioc a (a + L), A.indexWeight (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => A.score_nonpos_of_limit_norm_zero (hfin.2 _)
  refine ⟨⟨finite_parameters_for_polynomials, EffectiveMixedShimuraModelForm.UnitIntervalModel.isIntegerStep_combined a L hPointEq, ?_⟩, centered_norm_interval_clip_le A _ _ y, ?_, ?_⟩
  · simp only [LocalExpansionData.D]
    linarith
  · intro P
    ext1
    funext c
    rw [LocalExpansionData.step_reduce, EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer, EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer]
    split_ifs <;> rfl
  · obtain ⟨l, hl, hWeighted3⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => A.constrainedValue q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨l, (Finset.mem_Ioc.1 hl).1, (Finset.mem_Ioc.1 hl).2, ?_⟩
    have hIntervalSumLe := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => A.constrainedValue q n (y.step (j : ℝ))) _ hWeighted3
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hIntervalSumLe
    have expand : ∑ i ∈ Finset.Ioc a (a + L), A.constrainedValue q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), A.indexWeight (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.localHeight q (y.step (i : ℝ)) n := by
      simp only [LocalExpansionData.constrainedValue, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.B.localHeight q (y.step c) n) =
        Real.log q * (∫ c, A.B.localHeight q ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.B.localHeight q (y.step (i : ℝ)) n := by
      rw [hSplitQSum, mul_add]
    simp only [LocalExpansionData.localFiltrationValue, LocalExpansionData.D]
    rw [b_eq_integral_localHeight A q finite_parameters_for_polynomials.1 hn, b_eq_integral_localHeight A q hfin.1 hn]
    linarith

end ArithmeticCore.NumberFields.BoxEstimates
