/- Reading edition
Folds reals into the base window [1, p) by dividing by p, pulls bounded profiles back
along this map, and shows the pullbacks are admissible with matching integrals and
extremal indicator images.
-/

module

public import P.PrimeCoordinates.I.InverseDensityImageBounds
public import P.PrimeCoordinates.B.BoundedProfilesAndIntegralRealizations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

def foldToWindow (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurable_foldToWindow : Measurable (foldToWindow p) :=
  Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)
omit [Fact p.Prime] in
theorem foldToWindow_mem_Ico {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) : foldToWindow p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold foldToWindow
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), ((div_le_iff₀' hp).2 hx.2).trans_lt h₂⟩
def pull (γ : BoundedProfile (p := p)) (x : ℝ) : ℝ := γ.1 (foldToWindow p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantFiltrationPair a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (foldToWindow p)
theorem integral_pull_mul_eq (γ γ' : BoundedProfile (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hm : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [m, integral_map measurable_foldToWindow.aemeasurable hm.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring
theorem indicator_image_extremal [IsAlgClosed K] (hM : M.mass2 = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsExtremal := by
  have a₁ : IsAdmissibleExtension S.n fun _ => 1 := .const zero_le_one
  refine IsExtremal.coordinateSubmodule hM (S.J.sum_certificate_of_ae_add (a₁.indicator3 hA) (a₁.indicator3 hA.compl) a₁
    (.of_forall fun x => (indicator_self_add_compl_apply A (fun _ => 1) x).symm)) ?_ S.hPreservesExtremal
  rw [S.J.pairing2 (a₁.indicator3 hA) (a₁.indicator3 hA.compl)]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pull_admissible (γ : BoundedProfile (p := p)) : IsAdmissibleExtension S.n (pull γ) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_ae_bounds ((γ.2.1.comp measurable_foldToWindow).coe_nnreal_real.mul measurable_inv) C (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.2 (zero_le_one.trans hx1)
  have hγ : (γ.1 (foldToWindow p x) : ℝ) ≤ C := hC ⟨_, foldToWindow_mem_Ico h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (γ.1 _).2 hx0, (mul_le_of_le_one_right (γ.1 _).2 (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem pull_indicator_extremal [IsAlgClosed K] (hM : M.mass2 = 1) (I : Set ℝ) (γ : BoundedProfile (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).IsExtremal := by
  have hp : (0 : ℝ) < p := by linarith
  have a₁ : IsAdmissibleExtension S.n fun _ => 1 := .const zero_le_one
  let T := {x | γ.1 (foldToWindow p x) ≠ 0}
  have hT : MeasurableSet T := (γ.2.1.comp measurable_foldToWindow) (measurableSet_singleton 0).compl
  have hA : MeasurableSet (T ∩ Iio (p : ℝ)) := hT.inter measurableSet_Iio
  have hB : MeasurableSet (T ∩ Ici (p : ℝ)) := hT.inter measurableSet_Ici
  have hInvPSmul := (a₁.indicator3 hB).smul ((p : ℝ≥0) ^ (-1 : ℤ))
  refine IsExtremal.sum2 hM (S.J.sum_certificate_of_ae_add (a₁.indicator3 hA) hInvPSmul (S.pull_admissible h₁ h₂ γ) ?_) ?_
      (S.indicator_image_extremal hM hA)
    (((S.indicator_image_extremal hM hB).smul_zpow_p hM (-1)).congr hM
      (eqv_symm (S.J.eqv_smul _ (a₁.indicator3 hB) hInvPSmul (.of_forall fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hNeZero17 : x ∈ T
    · have hw : (γ.1 (foldToWindow p x) : ℝ) = foldToWindow p x := by
        have hI : foldToWindow p x ∈ I := mem_of_indicator_ne_zero (h _ ▸ show γ.1 (foldToWindow p x) ≠ 0 from hNeZero17)
        rw [h, indicator_of_mem hI, Real.coe_toNNReal _ (zero_le_one.trans (foldToWindow_mem_Ico h₁ h₂ hx).1)]
      rw [pull, hw, foldToWindow]
      by_cases hxp : x < p
      · simp [hNeZero17, hxp, hx0]
      · simp only [hxp, ite_false, mem_inter_iff, hNeZero17, mem_Iio, and_false, not_false_eq_true, indicator_of_notMem,
          mem_Ici, not_lt.1 hxp, and_self, indicator_of_mem, zpow_neg, zpow_one, NNReal.coe_inv, NNReal.coe_natCast]
        field_simp
        ring
    · have h0 : γ.1 (foldToWindow p x) = 0 := not_not.1 hNeZero17
      simp [pull, hNeZero17, h0]
  · rw [S.J.pairing2 (a₁.indicator3 hA) hInvPSmul]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x < p <;> simp [hx]

include S in
theorem coordinateTransport [IsAlgClosed K] (hM : M.mass2 = 1) : Nonempty (ProfileRealization X) := by
  have hlo : 0 < lo := zero_lt_one.trans h₁
  have hz := S.inv_admissible hlo
  have hγ := S.pull_admissible h₁ h₂
  have hfin : IsFiniteMeasure (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal (hz.integrable_mul_comp hz).hasFiniteIntegral
  refine ⟨{ m := S.m
            fin := by unfold m; infer_instance
            supp := ?_
            weight3 := fun γ => S.J.I (pull γ)
            add := fun γ γ' gammaSum h => S.J.sum_certificate_of_ae_add (hγ _) (hγ _) (hγ _)
                (.of_forall fun x => by simp [pull, h, add_mul])
            smul := fun c γ γ' h => S.J.eqv_smul c (hγ _) (hγ _) (.of_forall fun x => by simp [pull, h, mul_assoc])
            inner_eq_integral_mul := fun γ γ' => (S.J.pairing2 (hγ _) (hγ _)).trans (S.integral_pull_mul_eq γ γ')
            one := eqv_trans (S.J.torsion_eq_iff_mod_eq hz (hγ _) (.of_forall fun x => by simp [pull,
                BoundedProfile.const])) (S.inv_image_eqv hlo)
            indicator_profile := S.pull_indicator_extremal h₁ h₂ hM }⟩
  rw [m, Measure.map_apply measurable_foldToWindow measurableSet_Ico.compl]
  exact withDensity_absolutelyContinuous _ _ (S.supp.mono fun x hx => foldToWindow_mem_Ico h₁ h₂ hx)
end Spec

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
