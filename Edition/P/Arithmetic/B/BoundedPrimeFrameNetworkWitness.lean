/- Reading edition
Constructs a finite basic filtration with a local factor network and explicit bounds on
its degree, centered norm, and prime-dependent error.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

theorem exists_point_with_bounds (infinite_depth_scaling_laws : InfiniteDepthScalingLaws) (hR : layeredChainIndexLaws) (hG : layeredWeightEstimates) (hTransfer51 : UniversalLocalFactorNetworkLaws) (product_le_saturatedFamily : gradedFamilyOfGeodesicProfile)
    (hD : representationMetricEstimates) {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : ValueContext d n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : LocalGeodesicModel K dep τ) (hK : K.Std) (hS : RectangleRepresentation K dep τ)
    (s t : SignedDigitExpansion dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.isFiniteBasic y ∧ K.UniformlyBounded y ∧ K.WittRepresentable a.F (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      d.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.center2 ≤ K.Q * K.lam ∧
      localFiltrationValue d a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J := by
  have hN := hK.num
  have hRAtK := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).weight_bounds 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.qpow_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.hundred_mul_q_pow_le_of_lt_real (by norm_num)
  obtain ⟨y, hYProperty, hrp, hYBound⟩ := hK.lift16 a.F a.finiteBlockFiltration (G.wt dep s t)
    (fun α => ⟨(a.size α).1, infinite_depth_scaling_laws.var.2.1 a.F a.finiteBlockFiltration 0 a.hCoordFamily α⟩) hRAtK.card.2.2 hsum
  have hGradedFamily : StructuralData K.S a.F (10 * K.π) 0 :=
    (product_le_saturatedFamily K hN a.F a.F a.finiteBlockFiltration 1 a.hCoordFamily (fun α => (a.size α).2) hRAtK.card.2.2).2.1
  have hDoubleEstimate := (hD K hN a.F (G.wt dep s t) (G.wt dep s t) y y (K.invLogPow 60) (K.invLogPow 60) 100 100 1 1 hGradedFamily hrp hrp
    (by norm_num) (by norm_num) (le_trans (by norm_num) (hN.hundred_mul_q_pow_le_of_lt (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hScaledWeightBound : K.WittRepresentable a.F (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.invLogPow 50) 10 (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (hTransfer51 K hN (IsPlaneNorm dep)).mono a.F _ y _ _ _ _ _ _ hrp (hN.errorBound_antitone (by norm_num)) (by norm_num)
      (hN.one_le_q_pow 10)
  have hYUnitBound := a.auxiliary_structure_of_components 1 s t y one_pos hst hScaledWeightBound
  simp only [Nat.cast_one, one_mul] at hYUnitBound
  have hInvLogPowLeLam : K.invLogPow 60 ≤ K.lam := (hN.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.inv_log_pow_zero
  have hLamLeScaled : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.hundred_le_q_real2, hN.eventually_lam_pos]
  have hInvLogMulLe : K.invLogPow 60 * K.lam * K.J ≤ K.invLogPow 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hN.errorBound_antitone (by norm_num)) hN.eventually_lam_pos.le) hN.j_pos.le
  refine ⟨y, hrp.1.1, hYProperty, hrp, hYBound, ?_, ?_⟩
  · have := (abs_le.1 hDoubleEstimate).2
    linarith
  · unfold localFiltrationValue
    linarith

theorem descentStep_holds : DescentStepReduction := by
  intro infinite_depth_scaling_laws hR hG hTransfer51 product_le_saturatedFamily hD hAuxEstimate hT A d n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : SignedDigitExpansion dep → ℝ≥0, ∃ y : A.M.F, A.isFiniteBasic y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.UniformlyBounded y ∧ K.WittRepresentable a.F (G.wt dep s t) y (K.invLogPow 60) 100 1 ∧
      d.D y ≤ K.affineHeight2 a.finiteBlockFiltration (G.wt dep s t) + K.invLogPow 60 * K.lam * K.J ∧ norm2 y.center2 ≤ K.Q * K.lam ∧
      localFiltrationValue d a.q a.Λ y ≤ 2 * K.invLogPow 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_point_with_bounds infinite_depth_scaling_laws hR hG hTransfer51 product_le_saturatedFamily hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hAuxEstimate K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧ (l : ℝ) ≤ b * K.sig + 2 * K.invLogPow 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.invLogPow 4 * K.J) ≤ constrainedValue d a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_inv_log_pow_of_le_sixty (i := 4) (by norm_num)
      linarith
  choose level2 hPairLeft2 hPairRight3 hTail18 using hl
  exact ⟨⟨x, level2, hxf, hxr, fun s t b => ⟨hPairLeft2 s t b, hPairRight3 s t b⟩, hTail18⟩⟩

end ArithmeticCore.E.InfiniteDepthScaling
