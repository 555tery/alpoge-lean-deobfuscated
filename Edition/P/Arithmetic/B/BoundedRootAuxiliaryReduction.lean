/- Reading edition
Combines differentiation and exact weight extraction with the elimination hypothesis to
obtain bounded root auxiliary polynomials using the scale 8(m + 1)².
-/

module
public import P.Arithmetic.R.RootConstraintReductionConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace RootAuxiliaryFromConstraintsAndElimination2

theorem twice_succ_mul_le_eight_mul_sq {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ))) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end RootAuxiliaryFromConstraintsAndElimination2

theorem bounded_conclusion_of_root_stability : ∀ (_ : RootConstraintDerivativeStability) (_ : ExactWeightRootComponentExists), RootAuxiliaryFromConstraintsAndElimination2 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have hGammaLe : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, hhNonneg2, hh, hδ, hIAux5⟩ := hκ p hp K (Fin 2) (constantDepth 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ hGammaLe
  refine ⟨h, δ, hhNonneg2, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hIAux5)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have hDEstimate := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact RootAuxiliaryFromConstraintsAndElimination2.twice_succ_mul_le_eight_mul_sq hIc)
  simpa using hDEstimate

end ArithmeticCore.Gadget.LocalCertificateExistence
