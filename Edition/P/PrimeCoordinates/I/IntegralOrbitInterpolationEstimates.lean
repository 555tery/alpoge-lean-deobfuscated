/- Reading edition
Represents orbit interpolation by integral chart matrices and shifted step indicators,
then bounds its degree at zero and its reduction error away from sample nodes.
-/

module

public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.PrimeCoordinates.S.SampledGenericFiberScoreBounds

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone GenericFiberSampling

section Field
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k m : ℕ}

def successorChartMatrix (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem chartMatrix_castSucc_eq_cast (i : Fin (m + 1)) : LocalModels.chartMatrix (castSuccIndex K i : OnePoint K) =
    intMatrixCast K (successorChartMatrix i) := by
  rw [chartMatrix_coe]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [successorChartMatrix, castSuccIndex]

theorem successorChartMatrix_bound (i : Fin (m + 1)) : matrixHeight (successorChartMatrix i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [successorChartMatrix]
  omega

theorem indicator_data_adapted_off_nodes {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (chartData3 c h U).IsAdapted (x, 1) :=
  ⟨pointToModel_ne_zero x, fun v => by simpa [LocalModels.Data2.ratio_scalar_descends, chartData3, chartMatrix_coe,
      ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem interpolation_eq_genericFiber [Infinite K] (hM : M.mass2 = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    genericFiberPoint hM ν ϑ r z σ x = (ϑ • (chartData3 _ h (component2 ϑ r z σ)).eval2 (x, 1)).translate2 (-(r * ϑ)) := by
  rw [genericFiberPoint_of_injective hM h, ← LocalModels.Data2.supportFiltration_eval_of_adapted _
      (indicator_data_adapted_off_nodes h _ hx)]

theorem indicator_step_smul {W : EquivariantModel K} (g : RenamingGroup) (z : W.M.F) (a : ℝ) :
    Filtration2.indicator2 ((g • z).step a) = g • (Filtration2.indicator2 (z.step a) : W.M.F) :=
  (Filtration2.map_indicator _ (W.hActDim g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {k m : ℕ}

theorem exists_integral_successor_data {σ : Fin k → Fin (m + 1)} (h : Function.Injective (castSuccIndex ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.isFiniteBasic (Filtration2.indicator2 (U v))) :
    ∃ E : ArithmeticModel.IntegralSupportData A k, E.toData2 = chartData3 _ h U ∧ E.H = m + 1 ∧
        ∀ v, E.mappedLift v = successorChartMatrix (σ v) :=
  ⟨{ toData2 := chartData3 _ h U
     mappedLift := fun v => successorChartMatrix (σ v)
     cast := fun v => chartMatrix_castSucc_eq_cast (σ v)
     one := fun v => by simp [successorChartMatrix]
     fin := hU
     H := m + 1
     bound := fun v => successorChartMatrix_bound (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → RenamingGroup) {σ : Fin (2 * r) → Fin (m + 1)}

theorem shifted_steps_finite_and_degree (hA : DegreeEstimates d C) (hTheta13 : 0 < ϑ) (fin : A.isFiniteBasic z₀)
    (clippedFloor : IsDiscreteBounded z₀ ϑ (r * ϑ)) :
    (∀ v, A.isFiniteBasic (Filtration2.indicator2 (component2 ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (Filtration2.indicator2 (component2 ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := degree_eq_sum_step_indicators hA fin (show (0 : ℝ) < ϑ from hTheta13) clippedFloor
  simp only [component2, stepWindow, indicator_step_smul]
  exact ⟨fun v => (h₁ _).modularAction _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.D_modularAction _ (h₁ _)⟩

theorem interpolation_zero_finite_degree (hA : DegreeEstimates d C) (hTheta13 : 0 < ϑ) (fin : A.isFiniteBasic z₀)
    (clippedFloor : IsDiscreteBounded z₀ ϑ (r * ϑ))
    (h : Function.Injective (castSuccIndex ℚ ∘ σ)) :
    A.isFiniteBasic (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := shifted_steps_finite_and_degree g (σ := σ) hA hTheta13 fin clippedFloor
  obtain ⟨E, hE, hH, -⟩ := exists_integral_successor_data h h₁
  have off : ∀ v, (0 : ℚ) ≠ castSuccIndex ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : intPairToRat (0, 1) = (0, 1) := by simp [intPairToRat]
  have degree2 : E.degree2 = 2 * r := by simp [hE, LocalModels.Data2.degree2, chartData3]
  have hPointSpec := hA.evaluationDegree E (0, 1) isCoprime_one_right (by rw [point, hE]; exact indicator_data_adapted_off_nodes h _ off)
  rw [interpolation_eq_genericFiber A.mass h off, d.D_smul_translate]
  refine ⟨((ArithmeticModel.finite_basic_data_fiber _ h₁ _).smul _).translate2 _, ?_⟩
  rw [point, degree2, hH, hE] at hPointSpec
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (hPointSpec.trans_eq ?_) ϑ.2
  simp [ht, chartData3]

theorem dist_reduce_interpolation_le (P : Nat.Primes) (h : Function.Injective (castSuccIndex ℚ ∘ σ))
    (h' : Function.Injective (castSuccIndex (algClosureZMod P) ∘ σ)) {E : ArithmeticModel.IntegralSupportData A (2 * r)}
    (hE : E.toData2 = chartData3 _ h (component2 ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.mappedLift v =
        successorChartMatrix (σ v)) {δ : ℝ}
    (hδ : ∀ E' : LocalModels.Data2 (A.res P).M (2 * r), E.IsReduction P E' → ∀ x : ℤ × ℤ, E'.IsAdapted (x.1, x.2) →
      dist (A.restrictValue P (E.eval2 (intPairToRat x))) (E'.eval2 (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v,
          (x : algClosureZMod P) ≠ castSuccIndex _ (σ v)) :
    dist (A.restrictValue P (genericFiberPoint A.mass (castSuccIndex ℚ) ϑ r (fun i => g i • z₀) σ x))
      (genericFiberPoint (A.res P).mass (castSuccIndex _) ϑ r (fun i => g i • A.restrictValue P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ castSuccIndex ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.IsReduction P (chartData3 _ h' (component2 ϑ r (fun i => g i • A.restrictValue P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ chartMatrix_castSucc_eq_cast (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [chartData3, component2, stepWindow, ArithmeticModel.reduce_indicator, ← reduce_smul_action, ArithmeticModel.step_reduce]
  have key := hδ _ red (x, 1) (by simpa using indicator_data_adapted_off_nodes h' _ hx)
  rw [interpolation_eq_genericFiber _ h off, interpolation_eq_genericFiber _ h' hx, ArithmeticModel.reduce_translate,
      ArithmeticModel.reduce_smul, Filtration2.dist_translate_translate,
    MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [intPairToRat, hE] using key

end AuxiliaryTheory.PrimeCoordinates.ForwardStep
