/- Reading edition
Combines unit bounds for lattice relations and centered indicator norms with explicit
inverse logarithmic error estimates to establish the Liouville conclusion.
-/

import P.Arithmetic.I.InfiniteDepthScalingReductionDependencies
import P.Arithmetic.V.ValueContextPowerAndErrorArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.IsAdmissibleZeta
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem rel_mem_unit_interval2 (A : ArithmeticModel) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ValuedLattice.rel S T ∧ ValuedLattice.rel S T ≤ 1 := by
  have hm := (A.pl q).mass_eq_one
  refine ⟨sub_nonneg.2 (ValuedLattice.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (Filtration2.val_nonneg _)).trans ((Filtration2.val_le_total _).trans_eq hm)

private theorem normFromZero_indicator_le_one (A : ArithmeticModel) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
  have hm := (A.pl q).mass_eq_one
  have h₁ := Filtration2.norm_truncation_le hm (Filtration2.indicator2 T)
  have h₂ : norm2 (Filtration2.indicator2 T) ^ 2 ≤ 1 := (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 h₂)

private theorem invLogPow_budget_le_two {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ValueContext d n} (hK : K.Admissible6) :
    4 + 2 * (K.invLogPow 3 * K.J) + 2 * (K.invLogPow 10 * K.J) + K.invLogPow 10 * K.J +
      K.J * (2 * K.invLogPow 60 + 1 + 2 * K.invLogPow 10) + 2 * K.invLogPow 4 * K.J ≤ K.invLogPow 2 * K.J := by
  have hKBound := hK.eventually_one_le_J
  have hScaleSixty := hK.one_le_inv_log_pow_of_le_sixty (i := 60) (by norm_num)
  have a₁ := hK.hundred_mul_inv_log_pow_le_of_lt (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.hundred_mul_inv_log_pow_le_of_lt (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.hundred_mul_inv_log_pow_le_of_lt (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.hundred_mul_inv_log_pow_le_of_lt (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.invLogPow 3 + 2 * K.invLogPow 4 + 5 * K.invLogPow 10 + 7 * K.invLogPow 60 ≤ K.invLogPow 2 := by
    linarith [hK.errorBound_pos 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hKBound)
  have hScaleDiffMulNonneg := mul_nonneg (sub_nonneg.2 hScaleSixty) (zero_le_one.trans hKBound)
  nlinarith

theorem liouville_of_reductions : LiouvilleReduction := by
  intro hScalingLaws hInitialInput hFirstConseq hStepConseq hAuxInput hSecondConseq hThirdConseq hJointConclusion hUpperBound corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz hCountSlice hω hOmegaMem hx hx' hAtomCount hNonvanishing hEstimate
  obtain ⟨p, hPValid, hRayBound, hHeightBound⟩ := hCountSlice
  have hJNonneg : 0 ≤ K.J := hK.j_pos.le
  obtain ⟨y', hyProp, hsub⟩ := corner a hK hS V (fun β => ω (G.SignedDigitExpansion.slot β)) (fun β => hω _)
  have hXSizeLeQ : atomCount x ≤ K.Q := le_trans (Nat.le_add_right _ _) hAtomCount
  have hXAltSizeLeQ : atomCount x' ≤ K.Q := le_trans (Nat.le_add_left _ _) hAtomCount
  have hJointX := (hJointConclusion a hK hS V x hx hXSizeLeQ).1
  have hJoint := (hJointConclusion a hK hS V x' hx' hXAltSizeLeQ).1
  have hrep := (V.rep 0 (fun β => ω (G.SignedDigitExpansion.slot β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have hFirstInst := hFirstConseq K hK (IsPlaneNorm dep)
  have hMono := hFirstInst.mono a.F _ _ _ (K.invLogPow 50) _ 10 _ (K.Q ^ 10) hrep (hK.errorBound_antitone (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.one_le_q_pow 10)
  have hApply := hRayBound _ hMono
  have hValueBound : ∀ T, constrainedValue d a.q a.Λ T + K.J * pairing2 (Filtration2.indicator2 T).center2 (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).center2 -
      K.invLogPow 10 * K.J ≤ constrainedValue d a.q p T := by
    intro T
    have hΛ := (hScalingLaws.exact.hEstimate13 A d a.q a.Λ a.volume3).1 T 1
    have hp := (hScalingLaws.exact.hEstimate13 A d a.q p hPValid).1 T 1
    simp only [localFiltrationValue, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := hApply.2 (Filtration2.indicator2 T)
    have hn := mul_le_mul_of_nonneg_left (normFromZero_indicator_le_one A a.q T)
      (mul_nonneg (hK.errorBound_pos 10).le hJNonneg)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      constrainedValue d a.q p T ≤ K.J * pairing2 (Filtration2.indicator2 T).center2 (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).center2 + K.invLogPow 3 * K.J := by
    rintro T (rfl | rfl)
    · exact hUpperBound a hK hS V ω p (x ⊔ x') hω hPValid hRayBound ⟨hx, hx'⟩ hAtomCount
    · exact hUpperBound a hK hS V ω p (x ⊓ x') hω hPValid hRayBound ⟨hx, hx'⟩ hAtomCount
  have hDistZ := hHeightBound z hz hOmegaMem
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)) (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)) ≤
      2 * K.invLogPow 60 + 1 := by
    have h₁ := hFirstInst.mv a.F _ _ _ _ _ (a.mv z) a.hCoordFamily.1 hrep
    have h₂ := hFirstInst.off _ (G.survives dep z a.F) _ _ _ 99 _ (a.hAdapted9 z hz) h₁
    have h₃ : K.WittRepresentable a.F (G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) (a.mv z • V.x 0 fun β => ω (G.SignedDigitExpansion.slot β))
        (K.invLogPow 60) 99 1 := by
      have := (hStepConseq K a.F z 0 (fun β => ω (G.SignedDigitExpansion.slot β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hAuxInst := (hAuxInput K hK a.F a.F a.finiteBlockFiltration 1 a.hCoordFamily (fun α => (a.size α).2)
      (hInitialInput K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have hScaleZeroLe := hK.hundred_mul_q_pow_le_of_lt (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at hScaleZeroLe
      omega
    have hd := hSecondConseq K hK a.F _ _ _ _ _ _ 99 100 1 1 hAuxInst h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hGammaMem := (V.joinShiftedUnit 0 (fun β => ω (G.SignedDigitExpansion.slot β)) γ).2
  have hStepLe : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).step ((V.level2 0 (fun β => ω (G.SignedDigitExpansion.slot β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.SignedDigitExpansion.slot β), γ⟩ =
        (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)).step ((V.level2 0 (fun β => ω (G.SignedDigitExpansion.slot β)) γ : ℤ) : ℝ) := by
      simp only [LocalGeodesicModel.WeightedFiltrationData.val, a.actOn_zero]
      exact A.act.one Unit _
    rw [← e]
    exact hEstimate
  have hIB := hThirdConseq d K.J ((V.level2 0 (fun β => ω (G.SignedDigitExpansion.slot β)) γ : ℤ) : ℝ) (K.invLogPow 3 * K.J)
    (K.invLogPow 10 * K.J) (K.invLogPow 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.SignedDigitExpansion.slot β)) y'
    (x.eval V.val) (x'.eval V.val) hJointX hJoint hPValid hJNonneg hStepLe (hsub _ hNonvanishing) heU hValueBound hDistZ
  obtain ⟨hr0, hr1⟩ := rel_mem_unit_interval2 A a.q (x.eval V.val) (x'.eval V.val)
  have hValueZero : a.latticeValue 0 (x'.eval V.val) = constrainedValue d a.q a.Λ (x'.eval V.val) := by
    simp [LocalGeodesicModel.latticeValue, a.actOn_zero]
  have hValueMv : a.latticeValue z (x.eval V.val) = constrainedValue d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.level2 0 (fun β => ω (G.SignedDigitExpansion.slot β)) γ : ℤ) : ℝ) * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * ValuedLattice.rel (x.eval V.val) (x'.eval V.val) + 2 * K.invLogPow 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGammaMem hJNonneg) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.errorBound_pos 4).le) hJNonneg) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hyProp (by norm_num : (0 : ℝ) ≤ 2))) hJNonneg
  have hE := invLogPow_budget_le_two hK
  rw [hValueZero, hValueMv]
  linarith

end ArithmeticCore.E.InfiniteDepthScaling
