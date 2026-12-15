/- Reading edition
Bounds the norm of centered indicator filtrations by one and derives a scaled coefficient
bound with factor two from the prime frame hypothesis.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

namespace BoundedExpressionReduction

theorem norm_centered_bool_indicator_le_one2 (A : LocalExpansionData) (T : A.M.Sub Unit) : norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have h₁ := Filtration2.norm_truncation_le hm (Filtration2.indicator2 T)
  have h₂ : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 := (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 h₂)

theorem coordinate_bound_two_of_admissible {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) {z : ι → K.C → ℤ} (hz : a.IsAdmissibleExtension z) :
    HasScaledCoefficientBound K a.q a.SubmodulesInCoordinateSpan 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end BoundedExpressionReduction

open BoundedExpressionReduction

theorem bounded_expression_reduction : uniformityInputReduction := by
  intro hBaseTransfer hFiltrationLaws hStageInput hJointConclusion A n ι _ _ K dep τ a hK hS V z x hz hx hAtomCount
  have additionLawsExistIff := hFiltrationLaws K hK
  have hBase := hBaseTransfer K.S a.F
  obtain ⟨hGenerated, hRelation, hRep⟩ := hJointConclusion a hK hS V x hx hAtomCount
  have hIndicatorCondition : K.TowerSandwichBounds (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) :=
    (additionLawsExistIff.ind 1 _ 0 hGenerated hRelation hK.rho_one_le_and_coe (additionLawsExistIff.mono 0 1 0 additionLawsExistIff.zero zero_le_one)).1
  have hMoved := additionLawsExistIff.mv (a.mv z)⁻¹ _ hIndicatorCondition.1
  have hmid := hMoved.2.2.2.2 hIndicatorCondition
  have hinv := ((hStageInput K).2 dep z 0).2.2.1
  have hNegStage := ((hStageInput K).2 dep (-z) 0).2.2.2.1.1
  have hIndicatorFiltration : K.S.HasModApproxInvariantApprox a.F (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    hBase.mono _ _ _ _ _ _ _ (hRep 1) le_rfl (by linarith [hK.piBound2.1])
      (mul_le_mul_of_nonneg_right (hK.pow_mono2 (by norm_num)) hK.mu_nonneg)
  have hMoveTransfer := hBase.move (pairedCoordinateShear K dep z) (pairedCoordinateShear K dep (-z)) (a.mv z) _ _ _ _ _ a.hCoordFamily.1
    (a.hAdapted9 z (coordinate_bound_two_of_admissible a hz)) hNegStage hinv hIndicatorFiltration
  have htop := a.top _ _ hmid (by positivity) hMoveTransfer
  have hvol : (A.bracket2 a.q).volume3 (a.mv z • a.Λ) = 0 := (A.height_smul_origin_fixed a.q (a.mv z) a.Λ).1.trans a.volume3
  have h₃ := K.S.additionLawsExistIff.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.additionLawsExistIff.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.latticeValue z (x.eval V.val) =
      -A.localFiltrationValue a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) := by
    rw [← h₁]
    simp [LocalGeodesicModel.latticeValue]
  have hn : norm2 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)).center2 ≤ 1 := by
    rw [hMoved.2.1, Filtration2.truncation_smul, normOf_smul]
    simpa using norm_centered_bool_indicator_le_one2 A (x.eval V.val)
  have hKBound := hK.j_pos
  have e₁ : K.invLogPow 10 * K.J * norm2 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)).center2 ≤
      K.invLogPow 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.errorBound_pos 10).le hKBound.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.invLogPow 4 * K.J := by
    have := hK.prime_pow_real_pos 15
    have := hK.prime_pow_real_pos 4
    simp only [ValueContext.invLogPow, ValueContext.lam, Nat.cast_one]
    field_simp
  have e₃ : K.invLogPow 10 + K.invLogPow 4 + K.invLogPow 40 ≤ K.invLogPow 2 := by
    linarith [hK.errorBound_antitone (i := 3) (j := 10) (by norm_num), hK.errorBound_antitone (i := 3) (j := 4) (by norm_num),
      hK.errorBound_antitone (i := 3) (j := 40) (by norm_num), hK.hundred_mul_invLogPow_le (i := 2) (j := 3) (by norm_num),
      hK.errorBound_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hKBound.le
  rw [hΨ]
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
