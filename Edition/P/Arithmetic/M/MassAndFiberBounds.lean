/- Reading edition
Rewrites summed tails as a weighted sum and expresses mass through those tails. Proves
that mass differences of interlacing sequences lie in [0, nκ], and derives generic fiber
bounds from adaptedness.
-/

import P.Arithmetic.W.WindowWeightComparisonEstimates
import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms
import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds

open scoped NNReal BigOperators

namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.MassAndFiberBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E
    ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem sum_tails_eq_weighted_sum (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, level2 a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold EffectiveMixedShimuraModelForm.level2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem lattice_unitDim_eq (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    mass2 n κ a = κ * ∑ l ∈ Finset.range n, (level2 a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (sum_tails_eq_weighted_sum n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, EffectiveMixedShimuraModelForm.mass2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem interlacing_mass_difference_bounds : InterlacingMassDifferenceBounds := by
  intro n κ a a' hκ hPairCond
  simp only [lattice_unitDim_eq]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (level2 a l : ℝ) - level2 a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hPairCond l).1)
  have h1 : ∀ l ∈ Finset.range n, (level2 a l : ℝ) - level2 a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (hPairCond l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((level2 a l : ℝ) - level2 a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem generic_fiber_bounds_of_adaptedness (hoff : AdaptedOfWithinBounds) : LeftEstimate := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.IsAdapted (intPairToRat s) := hoff F s hs
  have degree2 : F.E.degree2 = k * ρ := by
    simp only [LocalModels.Data2.degree2, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨ArithmeticModel.finite_basic_data_fiber F.E.toData2 F.E.fin (intPairToRat s), ?_, ?_, ?_⟩
  · have h := IntegralEvaluation.supportFiltration_eval_boundedBy F.E off
    rw [degree2] at h
    exact h
  · show (F.E.eval2 (intPairToRat s)).mean2 = k * y.mean2
    rw [IntegralEvaluation.supportFiltration_degree_eq_sum F.E off]
    have e : ∀ v, (F.E.z v).mean2 = y.mean2 := fun v => by
      rw [F.component2 v]
      exact EquivariantModel.degree_actOn A.toEquivariantModel (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.evaluationDegree F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.component2 v]
      exact d.D_modularAction (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, degree2,
        F.H_eq_map_weight] at h
    show d.D (F.E.eval2 (intPairToRat s)) ≤ _
    unfold Datum3.UpperStack
    push_cast at h ⊢
    linarith

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.MassAndFiberBounds
