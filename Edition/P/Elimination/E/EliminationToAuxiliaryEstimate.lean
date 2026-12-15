/- Reading edition
Derives the auxiliary elimination statement from the elimination hypothesis by extracting
a nonzero polynomial and transforming its associated data.
-/

import P.Elimination.W.WittPolynomialEliminationAssembly

open MvPolynomial Finsupp AuxiliaryTheory.CoordinateModels.WittPolynomials
noncomputable section
namespace ArithmeticCore.PolynomialElimination

theorem auxiliary_of_elimination : EliminationToAuxiliary := by
  intro hE s m l hs hC p _ K _ _ _ r hr hp
  obtain ⟨P, hP0, hP⟩ := hC p K r hr
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := exists_nonzero_homogeneous_auxiliary hP hP0
  have hGammaLe : γ ≤ ((2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_weightAtMost_iff.1 (auxiliary_space_le_weight_le h1) a ha
    rw [mem_exactWeight_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  have hN : 1 ≤ 2 * ((8 * (m + 1) ^ 2 : ℕ) * (l + s)) := by
    have : 0 < 8 * (m + 1) ^ 2 := by positivity
    have : 1 ≤ l + s := by omega
    nlinarith
  obtain ⟨h, δ, hDeltaPos, hh, hδ, hI⟩ := hE p K 2 m _ P₁ γ hN hp h0 hγ hGammaLe
  refine ⟨h, δ, hDeltaPos, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (mem_span_derivative_products hγ (homogeneous_lift_exactWeight (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := diff_mem_auxiliary_space h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end ArithmeticCore.PolynomialElimination
