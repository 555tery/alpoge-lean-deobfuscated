/- Reading edition
Proves the interval removal integral identity and combines index weight, summability, and
local height estimates to establish the adjusted degree join and meet bound.
-/

import P.NumberFields.J.JoinDefectAndIntervalRemovalStatementsPart3

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates
open AuxiliaryTheory MetricCone ArithmeticCore.NumberFields.SlopeEstimates

private theorem sum_Ioc_split (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem sum_Ioc_shift (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem combined_step_intCast {A : LocalExpansionData} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [EffectiveMixedShimuraModelForm.UnitIntervalModel.step_outer]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem integral_eq_remove_interval_add_sum : IntervalRemovalIntegralIdentity := by
  intro A y R hy a L χ h₀ h₁
  have hEnlargedRadius : LocalModels.IsIntegerStep y (R + L + a.natAbs) := hy.of_le2 (by omega)
  have hrM : LocalModels.IsIntegerStep (EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (EffectiveMixedShimuraModelForm.UnitIntervalModel.isIntegerStep_combined a L hy).of_le2 (by omega)
  have hyI := hEnlargedRadius.integral_eq_sum χ h₀ h₁
  have hStepIntegral : ∫ c, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.integral_eq_sum χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hStepIntegral
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high hSqrtBound2
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.bounded2.high _ hj', h₀]
    have hyS := sum_Ioc_split (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hSumSplitAtAdd := sum_Ioc_split (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hSumSplitAtM := sum_Ioc_split (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := sum_Ioc_split (fun i =>
        χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hSumShift := sum_Ioc_shift (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [combined_step_intCast, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [combined_step_intCast, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((EffectiveMixedShimuraModelForm.UnitIntervalModel.combined_hypotheses (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hStepIntegral).symm

end ArithmeticCore.NumberFields.BoxEstimates.JoinMeetEstimates

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace AdjustedJoinMeetEstimates

theorem join_defect_away_nonneg_of_summable (A : LocalExpansionData) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.localJoinDefect ℓ S T) : 0 ≤ A.B.joinDefectAwayFrom q S T := by
  have h' : Real.log q * A.B.localJoinDefect q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.localJoinDefect ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold ArithmeticModel2.joinDefectAwayFrom ArithmeticModel2.joinDefect
  linarith

end AdjustedJoinMeetEstimates

theorem adjusted_join_meet_bound_of_parts (deg : JoinMeetEstimates.IndexWeightJoinMeetBound) (summable : JoinMeetEstimates.WeightedJoinDefectSummability)
    (hBoundInput5 : JoinMeetEstimates.LocalHeightJoinMeetBound) : ConstrainedValueJoinDefectBound := by
  intro A q n S T hS hT
  refine ⟨AdjustedJoinMeetEstimates.join_defect_away_nonneg_of_summable A q (summable A S T hS hT), ?_⟩
  have hDegreeBound := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (hBoundInput5 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold LocalExpansionData.constrainedValue ArithmeticModel2.joinDefectAwayFrom
  linarith [hb, hDegreeBound]

end ArithmeticCore.NumberFields.BoxEstimates

end

end
