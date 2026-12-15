/- Reading edition
Constructs four-point graded data, bounds the norm and integer steps of its generic fiber,
and applies the four-point abc estimate to produce an auxiliary filtration.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.AdditionalResults.N.NineModuleAggregateImport
import P.Auxiliary.S.SupportFiltrationTransformations
import P.Auxiliary.S.SupportFiltrationScores
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

variable {M : FiniteRankModel.{0} ℚ} {a c : ℕ}

private theorem norm_le_radius_of_integerStep (hM : M.mass2 = 1) {z : M.F} {ρ : ℕ} (h : LocalModels.IsIntegerStep z ρ) : MetricCone.norm2 z ≤ ρ := by
  obtain ⟨-, low, high⟩ := grid_bounded_one_iff_integer_step.2 h
  have sq := Filtration2.norm_sq_le_of_step_bounds low high
  rw [show AuxiliaryTheory.mass2 (M.Sub Unit) = 1 from hM, mul_one] at sq
  exact (pow_le_pow_iff_left₀ (normOf_nonneg z) (Nat.cast_nonneg ρ) two_ne_zero).1 sq

def fourPointConfiguration (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, LocalModels.IsIntegerStep (z v) (ρ v)) :
    LocalModels.Data2 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_first_rows_independent v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

theorem fourPointData_first_rows (z : Fin 4 → M.F) (ρ h) : (fun v => (fourPointConfiguration ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v
  fin_cases v <;> rfl

theorem fourPointData_isAdapted (z : Fin 4 → M.F) (ρ h) : (fourPointConfiguration ha hac z ρ h).IsAdapted (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (0 : ℚ) < c + a := by positivity
  fin_cases v <;> simp [LocalModels.Data2.ratio_scalar_descends, fourPointConfiguration, this.ne']

theorem fourPoint_genericFiber_norm_le (hM : M.mass2 = 1) {z₀ z₁ zLast y : M.F} (ρ) (h : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, y] v) (ρ v)) :
    MetricCone.norm2 ((fourPointConfiguration ha hac _ ρ h).eval2 (1, -1)) ≤
      MetricCone.norm2 (genericFiberOrZero hM (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y := by
  have p0 : ((1, -1) : ℚ × ℚ) ≠ 0 := by simp
  have hGradedTriple : ∀ v : Fin 3, LocalModels.IsIntegerStep (![z₀, z₁, zLast] v) (ρ v.castSucc) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2]
  have hGradedQuad : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, LocalModels.IsIntegerStep.topPath.mono (Nat.zero_le _)]
  obtain ⟨D, hg, hz, -⟩ := setup_exists (standardThreePoints_injective (K := ℚ)) hGradedTriple
  have drop : (fourPointConfiguration ha hac _ ρ hGradedQuad).supportFiltration.eval2 (1, -1) = D.supportFiltration.eval2 (1, -1) := by
    have e := LocalModels.support_genericFiber_reindex_translate D (fourPointConfiguration ha hac _ ρ hGradedQuad) Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa using e
    · refine ⟨![1, -1, 1] v, funext fun j => ?_⟩
      rw [hg]
      fin_cases v <;> fin_cases j <;> simp [fourPointConfiguration, zeroOneInfinity, LocalModels.chartMatrix]
    · rw [hz]
      fin_cases v <;> simp [fourPointConfiguration]
    · fin_cases w
      exacts [absurd ⟨0, rfl⟩ hw, absurd ⟨1, rfl⟩ hw, absurd ⟨2, rfl⟩ hw, rfl]
  have three : MetricCone.norm2 (D.supportFiltration.eval2 (1, -1)) = MetricCone.norm2 (genericFiberOrZero hM (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) := by
    have e : genericFiberOrZero hM (zeroOneInfinity ℚ) D.z (1, -1) = D.supportFiltration.eval2 (1, -1) := gluedFiber_eq_genericFiber hM D _ (fun v => ⟨1, by rw [hg, one_smul]⟩) p0
    rw [← e, hz]
    exact norm_gluedFiber_const hM standardThreePoints_injective (fun v => ⟨_, hGradedTriple v⟩) p0 (by simp)
  have hGradedRel := LocalModels.dist_supportFiltration_eval_le (fourPointConfiguration ha hac _ ρ h) (fourPointConfiguration ha hac _ ρ hGradedQuad) rfl (1, -1) p0
  rw [drop, LocalModels.Data2.supportFiltration_eval_of_adapted _ (fourPointData_isAdapted ha hac _ ρ h)] at hGradedRel
  have sum : ∑ v, dist (![z₀, z₁, zLast, y] v) (![z₀, z₁, zLast, 0] v) = MetricCone.norm2 y := by
    simp [Fin.sum_univ_four, MetricCone.norm2]
  rw [← three, add_comm, ← sum]
  exact (dist_triangle _ _ _).trans (add_le_add_left hGradedRel _)

theorem fourPoint_genericFiber_integerStep (z : Fin 4 → M.F) (ρ h) :
    LocalModels.IsIntegerStep ((fourPointConfiguration ha hac z ρ h).eval2 (1, -1)) (∑ v, ρ v) :=
  LocalModels.Data2.supportFiltration_eval_of_adapted _ (fourPointData_isAdapted ha hac z ρ h) ▸ (fourPointConfiguration ha hac z ρ h).supportFiltration_eval_boundedBy (by simp)

theorem exists_four_point_auxiliary {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} (hUpperBound7 : d.FourPointAbcBound C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ zLast y : A.M.F} {ρ₀ ρ₁ : ℕ} (hOneLeRhoZero : 1 ≤ ρ₀) (hOneLeRhoOne : 1 ≤ ρ₁)
    (fin : ∀ v, A.isFiniteBasic (![z₀, z₁, zLast, y] v)) (int : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : ArithmeticModel.LocalPointData A) : ∃ h' : A.M.F, A.isFiniteBasic h' ∧ LocalModels.IsIntegerStep h' (3 * ρ₀ + ρ₁) ∧
      MetricCone.norm2 h'.center2 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.adjustedD ν y + A.auxiliary_structure_of_components a y z₀ + A.auxiliary_structure_of_components b y z₁ + A.auxiliary_structure_of_components c y zLast + d.laurentVolumeCorrection y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (MetricCone.norm2 y.center2 * (MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y) +
          9 * ρ₁ ^ 2) + (d.adjustedD ν z₀ + d.adjustedD ν z₁ + d.adjustedD ν zLast) - d.adjustedD ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hc, hBound⟩ := h
  have hac : a < c := by omega
  have range : ∑ v, ![ρ₀, ρ₀, ρ₀, ρ₁] v = 3 * ρ₀ + ρ₁ := by simp [Fin.sum_univ_four]; ring
  have hRange := range ▸ fourPoint_genericFiber_integerStep ha hac _ _ int
  have center2 := Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass ((fourPointConfiguration ha hac _ _ int).eval2 (1, -1))
  refine ⟨_, ArithmeticModel.finite_basic_data_fiber _ fin _, hRange, center2.trans (norm_le_radius_of_integerStep A.mass hRange), fun hν => ?_⟩
  have ub := hUpperBound7 a b c (fourPointConfiguration ha hac _ _ int) ρ₀ ρ₁ ν ha hab hc hBound hOneLeRhoZero hOneLeRhoOne fin rfl (fourPointData_first_rows ha hac _ _ int) hν
  rw [show (fourPointConfiguration ha hac _ _ int).degree2 = 3 * ρ₀ + ρ₁ from range] at ub
  have norm := mul_le_mul_of_nonneg_left (center2.trans (fourPoint_genericFiber_norm_le ha hac A.mass _ int))
    (mul_nonneg (Real.log_natCast_nonneg c) (normOf_nonneg y.center2))
  refine ub.trans ?_
  change _ * MetricCone.norm2 y.center2 * _ + _ + (d.adjustedD ν z₀ + d.adjustedD ν z₁ + d.adjustedD ν zLast) - _ + _ ≤ _
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
