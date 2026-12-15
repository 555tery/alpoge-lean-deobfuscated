/- Reading edition
Bounds the mass difference for interlacing tails, establishes degree and first moment
formulas for admissible fibers, and proves their centered norms agree.
-/

import P.ExplicitBounds.T.TranslatedIntegralSupportFamilies
import P.Auxiliary.I.IntegralEvaluationAndFiltrationNorms
import P.Auxiliary.S.SupportDegreeAndReductionDefectBounds
import P.Auxiliary.S.SupportFiltrationScores
import P.Auxiliary.F.FiltrationTruncationGeometry

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithBounds.TowerApproximation2

private theorem mass_eq_mul_sum_tails (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    mass2 n κ a = κ * ∑ l ∈ Finset.range n, (level2 a l : ℝ) := by
  simp only [EffectiveMixedShimuraModelForm.mass2, EffectiveMixedShimuraModelForm.level2, NNReal.coe_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : (Finset.range n).filter (· ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp only [apply_ite NNReal.toReal, NNReal.coe_zero, mul_ite, mul_zero, ← Finset.sum_filter,
    this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

def interlacingMassBounds : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → InterlacingTails a a' →
    0 ≤ mass2 n κ a - mass2 n κ a' ∧ mass2 n κ a - mass2 n κ a' ≤ n * κ

theorem interlacing_mass_bounds : interlacingMassBounds := by
  intro n κ a a' hκ hi
  simp only [mass_eq_mul_sum_tails]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 (mod_cast (hi l).1)), ?_⟩
  calc κ * ∑ l ∈ Finset.range n, ((level2 a l : ℝ) - level2 a' l)
      ≤ κ * ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          sub_le_iff_le_add'.2 (mod_cast (hi l).2.1)) hκ
    _ = n * κ := by simp [mul_comm]

def fiberArithmeticBounds : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n) (s : ℤ × ℤ),
    A.isFiniteBasic y → F.IsAdmissiblePair s → A.isFiniteBasic (F.fiber2 s) ∧ LocalModels.IsIntegerStep (F.fiber2 s) (k * ρ) ∧
        (F.fiber2 s).mean2 = k * y.mean2 ∧
      d.D (F.fiber2 s) ≤ F.degreeBudget3 S + (k * ρ : ℝ) ^ 2 * ht s

theorem fiber_arithmetic_bounds : fiberArithmeticBounds := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have hoff := adapted_of_admissiblePair F s hs
  have hR : F.nodeIntegralSupportData.degree2 = k * ρ := by simp [LocalModels.Data2.degree2, F.radius_eq]
  have hz : ∀ v, F.nodeIntegralSupportData.z v = A.modularAction (F.translation v) y := F.zEq
  refine ⟨ArithmeticModel.finite_basic_data_fiber F.nodeIntegralSupportData.toData2 F.nodeIntegralSupportData.fin
      (intPairToRat s), hR ▸ IntegralEvaluation.supportFiltration_eval_boundedBy F.nodeIntegralSupportData hoff,
    ?_, ?_⟩
  · simp [TranslationFamily.fiber2, IntegralEvaluation.supportFiltration_degree_eq_sum F.nodeIntegralSupportData hoff,
      hz, EquivariantModel.degree_actOn]
  · have h := S.hScaleBound29.evaluationDegree F.nodeIntegralSupportData s hs.1 hoff
    simp only [hz, d.D_modularAction _ hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hR, F.H_eq_map_weight] at h
    simp only [TranslationFamily.fiber2, TranslationFamily.degreeBudget3]
    push_cast at h ⊢
    linarith

private theorem centered_fiber_norm_sq_eq {A : ArithmeticModel} {σ : Type} [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ :
    σ}
    {y : A.M.F} {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π')
    (s : ℤ × ℤ) (hs : F.nodeIntegralSupportData.IsAdapted (intPairToRat s)) :
    norm2 (F.fiber2 s).center2 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.nodeIntegralSupportData.degree2),
          FiniteRankModel.size2 (F.nodeIntegralSupportData.product_le_sections (e + 1)) -
        (2 * F.nodeIntegralSupportData.degree2 + 1) * ∑ v, (F.nodeIntegralSupportData.z v).mean2 -
            F.nodeIntegralSupportData.degree2 * (F.nodeIntegralSupportData.degree2 + 1) * A.M.mass2 -
        (∑ v, (F.nodeIntegralSupportData.z v).mean2) ^ 2 := by
  have hlg := LocalModels.Data2.sum_dim_product_eq_norm_sq F.nodeIntegralSupportData.toData2 hs.1
  have hFieldAux := LocalModels.Data2.supportFiltration_degree_eq_sum F.nodeIntegralSupportData.toData2 hs.1
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted F.nodeIntegralSupportData.toData2 hs] at hlg hFieldAux
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass
  rw [Filtration2.normOf_truncation_sq hm, TranslationFamily.fiber2, hFieldAux]
  linarith

def centeredFiberNormInvariant : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.IsAdmissiblePair s →
        F.IsAdmissiblePair s' → norm2 (F.fiber2 s).center2 = norm2 (F.fiber2 s').center2

theorem centered_fiber_norm_invariant : centeredFiberNormInvariant := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have h₀ : 0 ≤ norm2 (F.fiber2 s).center2 := dist_nonneg
  have h₀' : 0 ≤ norm2 (F.fiber2 s').center2 := dist_nonneg
  rw [← pow_left_inj₀ h₀ h₀' two_ne_zero, centered_fiber_norm_sq_eq F s (adapted_of_admissiblePair F s hs),
    centered_fiber_norm_sq_eq F s' (adapted_of_admissiblePair F s' hs')]

end ArithBounds.CoordinateTranslation
