/- Reading edition
Combines cancellation and approximation laws to realize multiplication of a nonzero-index
Witt coordinate by a Teichmüller unit through a geometric limit of torus actions.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2
import P.CoordinateModels.F.FourPointTorusCancellation

open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

private theorem update_smul_comm (c s : ResidueClosureWittVectors p) (v : WittCoordinates3 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem coordGrading_cancels_zeta {a : ℕ} (ha : a ≠ 0) {N : Condition p m} (hN : N.FG) (h : N ≤ toFamily2 (basisVector 0)) :
    (X.coordGrading a).CancelsOnSteps (X.ζ N) := by
  have hBotSpecialization := CoordinateSplitting.homogeneous_single_of_split (N := N) (N' := ⊥) (a := a)
    (h.trans (CoordinateSplitting.basisLine_le_hyp_of_ne 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at hBotSpecialization
  exact X.gradingOf_cancels_zeta (.inl hN) hBotSpecialization

private theorem over_compatible_tor_smul {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) {y : Ω.F} (hy : X.Over {N | compatibleAt 1 0 N} y) :
    X.Over {N | compatibleAt 1 0 N} (unitAction2 ((X.coordGrading a).tor p D r) • y) := by
  refine TorusOrbits.Over.scaleParameter ?_ hy
  rw [GradingRep.tor_val]
  refine TorusOrbits.CommutesOver.subst_computed_inputs ?_ ?_ _
  · rw [X.coordGrading_up]
    exact TorusOrbits.Over.zeta (CoordinateSplitting.other_basisLine_hyp_compatible ha).1
  · rw [X.coordGrading_down]
    exact TorusOrbits.Over.zeta (CoordinateSplitting.other_basisLine_hyp_compatible ha).2

theorem line_law_torus_move : LineLawTorusMove := by
  intro lim cancel hAuxCondition p _ m Ω κ X O a t v j y ha hNz hj ⟨hy, hYAux⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have hActionLinearCombo : ∀ D, unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • X.ζ (linearCombo (basisVector 0) (m + 1 - j)) =
      X.ζ (linearCombo (basisVector 0) (m + 1 - j)) := fun D =>
    PairedCoordinateShears.tor_smul_eq_of_cancels (coordGrading_cancels_zeta ha (linePoint_fg _ _) (CoordinateSplitting.linePoint_le_span _ _)) D _
  have hActionFixesBasisFamily : ∀ D, unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • X.ζ (toFamily2 (basisVector 0)) = X.ζ (toFamily2 (basisVector 0)) := fun D =>
    PairedCoordinateShears.tor_smul_eq_of_cancels (coordGrading_cancels_zeta ha (Submodule.fg_span_singleton _) le_rfl) D _
  have hActionSumEq : ∀ D, (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0)) =
      unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (toFamily2 (basisVector 0)) := by
    intro D
    calc _ = unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) •
          ((y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂ X.ζ (toFamily2 (basisVector 0))) := by
          rw [ValPreservingAut.smul_box, ValPreservingAut.smul_box, hActionLinearCombo, hActionFixesBasisFamily]
      _ = _ := by rw [hYAux, ValPreservingAut.smul_box, hActionFixesBasisFamily]
  have h0 : ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v) 0 = 0 := by simp [hNz]
  obtain ⟨c, hc⟩ := O.lim_mem a t _ ha h0
  rw [update_smul_comm] at hc
  have hEventuallyControlledSum : ∀ᶠ D in atTop, ControlledApprox ((unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y ⊞₂ X.ζ (linearCombo (basisVector 0) (m + 1 - j))) ⊞₂
      X.ζ (toFamily2 (basisVector 0))) (O.pt ((p : ResidueClosureWittVectors p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : PrimeFieldClosure p) * v a)) ⊞₂
      X.ζ (toFamily2 (basisVector 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [hActionSumEq]
    refine (hD.box (ControlledApprox.refl2 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, hControlledFrom⟩ := eventually_atTop.1 hEventuallyControlledSum
  have hExistsControlledTail : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, ControlledApprox (unitAction2 ((X.coordGrading a).tor p D (inverseFrobeniusUnit D t)) • y)
      (unitAction2 ((X.coordGrading a).tor p D' (inverseFrobeniusUnit D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (over_compatible_tor_smul ha D _ hy) (over_compatible_tor_smul ha D' _ hy) ?_
    refine ((hControlledFrom D hD).trans (hControlledFrom D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 hExistsControlledTail
  refine ⟨y', ⟨hAuxCondition p m Ω κ X _ _ y' (fun D => over_compatible_tor_smul ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, hEventuallyControlledSum⟩
  simpa using (hD.box (ControlledApprox.refl2 (X.ζ (linearCombo (basisVector 0) (m + 1 - j))) le_rfl)).box (ControlledApprox.refl2 (X.ζ (toFamily2 (basisVector 0))) le_rfl)

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
