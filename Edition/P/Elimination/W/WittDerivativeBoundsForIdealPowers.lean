/- Reading edition
Shows that derivative containment in an ideal is additive under multiplication of weight
thresholds and applies this to powers of an elimination ideal.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WeightedWittEliminationIdeals

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (CoordPolynomial K (constantDepth r n))}

private theorem derivatives_mem_ideal_add {θ : ℝ} {A B : CoordPolynomial K (constantDepth r n)} (hA :
    DerivativesInIdeal p q θ A) (hB : DerivativesInIdeal p q θ B) :
    DerivativesInIdeal p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem derivatives_mem_ideal_mul {s t : ℝ} {A B : CoordPolynomial K (constantDepth r n)} (hA :
    DerivativesInIdeal p q s A) (hB : DerivativesInIdeal p q t B) :
    DerivativesInIdeal p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [diff_mul]
  refine Ideal.sum_mem _ fun x hx => ?_
  have hIndexWeightAdd : indexWeight p 1 x.1 + indexWeight p 1 x.2 = indexWeight p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, multiIndexWeight_add]
  by_cases h₁ : indexWeight p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem idealPowerDerivativeBound : IdealPowerDerivativeBound := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ derivativeIdeal p c Q, DerivativesInIdeal p q δ A := fun A hA I hI =>
    hq (PolynomialElimination.eliminationSpace_mono (by linarith) Q (PolynomialElimination.D_mem_of_mem_eliminationSpace hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : DerivativesInIdeal p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => derivatives_mem_ideal_mul (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => derivatives_mem_ideal_add hx hy
    convert h using 2
    push_cast
    ring

end ArithmeticCore.PolynomialElimination
