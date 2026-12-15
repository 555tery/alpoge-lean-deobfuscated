/- Reading edition
Bounds the loss in moving derivative support under further differentiation and proves that
sufficiently small derivative weights increase the root constraint parameter by one.
-/

module
public import P.Arithmetic.R.RootConstraintReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RootConstraintDerivativeStability

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem derivative_mem_moving_support_space {θ : WittVector p K} {e : ℕ} {g : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))}
    (h : P ∈ movingDerivativeSupportSpace p K m θ e g) (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    D p K I P ∈ movingDerivativeSupportSpace p K m θ e (g - (e + m + 1) * indexWeight p 1 I) := by
  simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro J
  rw [← Module.End.mul_apply, diff_mul_diff_eq_sum, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hIndexWeightAdd : indexWeight p 1 L = indexWeight p 1 J + indexWeight p 1 I := by
    have hSlotDegreeAdd : slotDegree p L = slotDegree p J + slotDegree p I := by simpa using hL
    simp only [indexWeight_eq_sum, hSlotDegreeAdd, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hL' := h L
  rw [supportLowerBound, mem_restrictSupport_iff] at hL' ⊢
  intro a ha
  refine le_trans (le_of_eq ?_) (Set.mem_ofPred_eq ▸ hL' ha)
  rw [hIndexWeightAdd]; ring

end RootConstraintDerivativeStability

open RootConstraintDerivativeStability in
theorem root_constraint_derivative_stability : RootConstraintDerivativeStability := by
  intro p _ K _ m q θ r l T s P I hP hI
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  simp only [rootConstraintSpace, Submodule.mem_inf, Submodule.mem_iInf] at hP ⊢
  obtain ⟨hd, hSupportCondition⟩ := hP
  refine ⟨?_, fun v e he hExponentCondition => ?_⟩
  · have h := deriv_mem_weightedDegLe I hd
    rw [mem_weightAtMost_iff] at h ⊢
    intro a ha
    refine (h a ha).trans ?_
    nlinarith
  · have h := derivative_mem_moving_support_space (hSupportCondition v e he hExponentCondition) I
    simp only [movingDerivativeSupportSpace, Submodule.mem_iInf, Submodule.mem_comap] at h ⊢
    intro J
    have hRestrictSupport := h J
    rw [supportLowerBound, mem_restrictSupport_iff] at hRestrictSupport ⊢
    intro a ha
    refine le_trans ?_ (Set.mem_ofPred_eq ▸ hRestrictSupport ha)
    have hOneLeE : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * indexWeight p 1 I ≤ 2 * (m + 1) * e * indexWeight p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * indexWeight p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    nlinarith

end ArithmeticCore.Gadget.LocalCertificateExistence
