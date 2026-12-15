/- Reading edition
Shows that derivatives of bounded weight satisfy the certificate conditions and combines
auxiliary polynomial existence with elimination to obtain a homogeneous certificate.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework

open MvPolynomial
noncomputable section
namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem mem_vanishing_conditions_of_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} (h : P ∈ vanishingConditions p K m v e g) (hg : g' ≤ g) :
        P ∈ vanishingConditions p K m v e g' := by
  refine mem_vanishingConditions_iff.2 fun I => ?_
  have hI := mem_vanishingConditions_iff.1 h I
  rw [supportLowerBound, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem derivative_mem_certificate_space {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ exactWeight p _ K 1 N)
    (hMemFiltration2 : ∀ j : Fin 2, P ∈ weightAtMost p _ K (indicatorWeight2 {j}) (N - d - i))
    (hVanish21 : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ vanishingConditions p K m v e ((e - 1) * d))
    {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : indexWeight p 1 I ≤ 4 * m + 3) : D p K I P ∈ certificateSpace p K r m d N := by
  have h1 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [certificateSpace, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he hSupport => ?_⟩
  · have hD := deriv_mem_weightedDegLe I (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hPN a ha).le)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ indexWeight p (indicatorWeight2 {j}) I :=
      indexWeight_nonneg (fun l => by unfold indicatorWeight2; split_ifs <;> norm_num) I
    have hD := deriv_mem_weightedDegLe I (hMemFiltration2 j)
    exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine mem_vanishing_conditions_of_le (derivative_vanishingConditions (hVanish21 v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem certificate_of_auxiliary_and_elimination : CertificateOfAuxiliaryAndElimination := by
  intro aux elim r m d i N T hT hm hi hN hAuxParam p _ hr hκ
  obtain ⟨P, hP0, hPN, hMemFiltration2, hVanish21⟩ := aux p (PrimeFieldClosure p) m d i N T hT hm hi hAuxParam
  obtain ⟨h, δ, hDeltaSpec, hh, hδ, hI⟩ := elim p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, hDeltaSpec, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (mem_span_derivative_products hPN (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (derivative_mem_certificate_space hr hi hPN hMemFiltration2 hVanish21 ?_) hA
  push_cast at hIc
  linarith

end ArithmeticCore.AbcCriteria
