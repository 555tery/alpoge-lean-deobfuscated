/- Reading edition
Expresses a level-eight theta null for a symmetric period matrix as a theta characteristic
multiplied by an exponential of a rational dot product.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.T.ThetaNullsWithEighthCharacteristics

open Module Matrix Transcendence.K Torsion5
open AbelianVarietyArithmetic
open scoped InnerProductSpace
noncomputable section
namespace diagonalEqualizer

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : ComplexSubfield} [NumberField M] {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers}

theorem level_eight_null_eq_theta_char {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) 8) (h : Ω.IsSymm) :
    LevelEightTheta.null Ω b = ex ((hpq2 b).1 ⬝ᵥ (hpq2 b).2 : ℚ) * thetaChar Ω (withTensor (hpq2 b)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin g → ℂ, x = fun i => (b.1 i : ℂ) / 8 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin g → ℂ, y = fun i => (b.2 i : ℂ) / 8 := ⟨_, rfl⟩
  have a₁ : hcLe2 (withTensor (hpq2 b)).1 = x := funext fun i => by simp [hx, hcLe2, withTensor, hpq2]
  have a₂ : hcLe2 (withTensor (hpq2 b)).2 = y := funext fun i => by simp [hy, hcLe2, withTensor, hpq2]
  have a₃ : (((hpq2 b).1 ⬝ᵥ (hpq2 b).2 : ℚ) : ℂ) = x ⬝ᵥ y := by simp [hx, hy, hpq2, dotProduct]
  rw [thetaChar, Transcendence.K.doubleLowerThreshold, remaining_condition, a₁, a₂, a₃, ← mul_assoc, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  obtain ⟨z, hz⟩ : ∃ z : Fin g → ℂ, z = fun i => (l i : ℂ) := ⟨_, rfl⟩
  have c₁ : (fun i => l i + (b.1 i : ℂ) / 8) = z + x := by rw [hx, hz]; rfl
  have c₂ : (fun i => (b.2 i : ℂ) / 4) = 2 • y := funext fun i => by
    simp only [hy, Pi.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have c₃ : x ⬝ᵥ Ω *ᵥ z = z ⬝ᵥ Ω *ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]
  rw [c₁, c₂, ← hz, ex, ex, ex, ← Complex.exp_add, ← Complex.exp_add]
  simp only [two_smul, mulVec_add, dotProduct_add, add_dotProduct, c₃]
  congr 1
  ring

end diagonalEqualizer

end
