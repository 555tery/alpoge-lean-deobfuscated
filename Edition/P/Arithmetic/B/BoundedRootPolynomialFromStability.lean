/- Reading edition
Combines derivative stability and exact weight extraction with auxiliary polynomial
existence and a derivative ideal certificate to obtain a bounded homogeneous root
polynomial.
-/

module
public import P.Arithmetic.R.RootConstraintReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RootAuxiliaryFromConstraintsAndElimination

theorem scaled_derivative_weight_le_quadratic {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ)) + 1 + 2) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end RootAuxiliaryFromConstraintsAndElimination

theorem auxiliaryToBoundedConclusion_holds : ∀ (_ : RootConstraintDerivativeStability) (_ : ExactWeightRootComponentExists), RootAuxiliaryFromConstraintsAndElimination := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hGammaLe : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hAuxSpec, hh, hδ, hDeltaSpec⟩ := hκ p hp K P₁ γ h0 hγ hGammaLe
  refine ⟨h, δ, hAuxSpec, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hDeltaSpec)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have hDEstimate := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact RootAuxiliaryFromConstraintsAndElimination.scaled_derivative_weight_le_quadratic hIc)
  simpa using hDEstimate

end ArithmeticCore.Gadget.LocalCertificateExistence
