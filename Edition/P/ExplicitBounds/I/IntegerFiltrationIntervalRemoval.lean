/- Reading edition
Splits step integrals into retained and removed terms to bound the adjusted degree change
when deleting an interval from an integer filtration.
-/

import P.ExplicitBounds.L.LocalDegreeEstimateStatements
import P.Auxiliary.M.MidShiftSplitOfIntegerFiltrations
import P.Auxiliary.I.IntegerStepBoundedFiltrations
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.F.FiltrationTruncationGeometry

open scoped NNReal
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

private theorem sum_Ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_translate (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem step_remove_interval_int {A : ArithmeticModel} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem integral_step_remove_interval {A : ArithmeticModel} {y : A.M.F} {R : ℕ}
    (hy : LocalModels.IsIntegerStep y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have hNegAbsLe := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.of_le2 (by omega : R ≤ N)).integral_eq_sum χ h₀ h₁,
    ((EffectiveMixedShimuraModelForm.UnitIntervalModel.isIntegerStep_combined a L hy).of_le2 (by omega :
        R + L ≤ N)).integral_eq_sum χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.bounded2.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, step_remove_interval_int, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, step_remove_interval_int, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := sum_Ioc_translate (fun j => χ (y.step (j : ℝ))) a M L
  have := sum_Ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := sum_Ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := sum_Ioc_split (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := sum_Ioc_split (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem remove_interval_const {A : ArithmeticModel} (a c : ℝ) (k : ℝ≥0) :
    EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses a k (Filtration2.const c : A.M.F) =
        Filtration2.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer, Filtration2.step_const]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem interval_removal_bounds : IntervalRemovalBounds := by
  intro A d q n y R L a hn hfin hPointEq hL
  have hDegStep := integral_step_remove_interval hPointEq a L d.deg d.deg_bot d.deg_top
  have hStepAux := integral_step_remove_interval hPointEq a L (fun S => A.localHeight q S n)
    (localHeight_bot q n) (localHeight_top_of_volume_zero q hn)
  set z := EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y
  have hz : A.isFiniteBasic z := hfin.of_step_range_subset EffectiveMixedShimuraModelForm.UnitIntervalModel.steps_from_outer
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have hSumDegNonpos : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, EffectiveMixedShimuraModelForm.UnitIntervalModel.isIntegerStep_combined a L hPointEq, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [DegreeTheory.D]
    linarith
  · have center : dist y (Filtration2.const (Filtration2.mean2 y)) = norm2 y.center2 := by
      have e := Filtration2.dist_const_sq hm y (Filtration2.mean2 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (normOf_nonneg _) two_ne_zero).1 e
    calc norm2 z.center2
        ≤ dist z (Filtration2.const (max (min (Filtration2.mean2 y) (a : ℝ)) (Filtration2.mean2 y - (L : ℝ≥0)))) :=
          Filtration2.normOf_truncation_le_dist_const hm _ _
      _ = dist z (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0)
          (Filtration2.const (Filtration2.mean2 y) : A.M.F)) := by
          rw [remove_interval_const]
      _ ≤ dist y (Filtration2.const (Filtration2.mean2 y)) := EffectiveMixedShimuraModelForm.UnitIntervalModel.dist_outer_le _ _
      _ = norm2 y.center2 := center
  · ext1
    funext c
    rw [ArithmeticModel.step_reduce, EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer,
        EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer]
    split_ifs <;> rfl
  · obtain ⟨c, hc, hCMax⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => adjustedDegree3 d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ hCMax
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [adjustedDegree3, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [adjustedFiltrationDegree, adjustedDegree3, DegreeTheory.D]
    rw [b_eq_integral_localHeight q hz.1 hn, b_eq_integral_localHeight q hfin.1 hn, hStepAux, mul_add]
    linarith

end ArithBounds.LocalDegreeBounds
