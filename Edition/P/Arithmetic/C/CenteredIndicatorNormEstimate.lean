/- Reading edition
Bounds the norm of a centered Boolean indicator filtration by one and applies this
estimate with auxiliary prime frame hypotheses.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem normFromZero_indicator_le_one (A : ArithmeticModel) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
  have hm := (A.pl q).mass_eq_one
  have h₁ := Filtration2.norm_truncation_le hm (Filtration2.indicator2 T)
  have h₂ : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 := (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 h₂)

theorem witnessExistence_holds : WitnessExistenceReduction := by
  intro baseInput hFieldInput independentInput hAtomInput
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx hAtomCount
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, near_fixed_mono, -⟩ := baseInput.patchState
  have hFieldProp := hFieldInput K hK
  obtain ⟨hGenerated, hRelation, hRep⟩ := hAtomInput a hK hS V x hx hAtomCount
  have hIndicatorCondition : K.TowerSandwichBounds (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) :=
    (hFieldProp.ind 1 _ 0 hGenerated hRelation hK.rho_one_le_and_coe (hFieldProp.mono 0 1 0 hFieldProp.zero zero_le_one)).1
  have hMoved := hFieldProp.mv (a.mv z)⁻¹ _ hIndicatorCondition.1
  have hmid := hMoved.2.2.2.2 hIndicatorCondition
  have hEvalProp : HasBoundedFibers.HasModApproxInvariantApprox K.S a.F (((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    near_fixed_mono K.S a.F _ _ _ _ _ _ _ (hRep 1) le_rfl (by linarith [hK.piBound2.1])
      (mul_le_mul_of_nonneg_right (hK.pow_mono2 (by norm_num)) hK.mu_nonneg)
  have hIndependent := independentInput K.S a.F z (a.mv z) _ _ _ _ _ a.hCoordFamily.1 (a.hAdapted9 z hz) hEvalProp
  have htop := a.top _ _ hmid (by positivity) hIndependent
  have hvol : (A.pl a.q).volume3 (a.mv z • a.Λ) = 0 := (A.height_smul_origin_fixed a.q (a.mv z) a.Λ).1.trans a.volume3
  have h₃ := (baseInput.exact.hEstimate13 A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (baseInput.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toEquivariantModel.modularAction (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.latticeValue z (x.eval V.val) =
      -localFiltrationValue d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)) := by
    rw [← h₁]
    simp [LocalGeodesicModel.latticeValue]
  have hn : norm2 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 (x.eval V.val)).center2 ≤ 1 := by
    rw [hMoved.2.1, Filtration2.truncation_smul, normOf_smul]
    simpa using normFromZero_indicator_le_one A a.q (x.eval V.val)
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
      hK.errorBound_antitone (i := 3) (j := 40) (by norm_num), hK.hundred_mul_inv_log_pow_le_of_lt (i := 2) (j := 3) (by norm_num), hK.errorBound_pos 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hKBound.le
  rw [hΨ]
  linarith
end ArithmeticCore.E.InfiniteDepthScaling
