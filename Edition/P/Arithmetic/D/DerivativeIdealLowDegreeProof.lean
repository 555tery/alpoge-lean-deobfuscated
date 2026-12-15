/- Reading edition
Proves by induction on the excess depth S that a nonzero exact-weight Witt polynomial
admits a nonzero low degree homogeneous polynomial whose Frobenius lift lies in its
derivative ideal.
-/

module
public import P.Arithmetic.D.DerivativeIdealLowDegreeStatement
import all P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

@[expose] public section

namespace ArithmeticCore.UniformSelection.ExplicitInequalities2
open AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem derivative_ideal_existence : DerivativeIdealLowDegree := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (hUpper8.trans_le hN), PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (iteratedSquareBound S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (iteratedSquareBound S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, hUpper8, rfl⟩ := exists_homogeneous_lift_depth_one h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (hUpper8.trans_le hN)),
          PolynomialElimination.self_mem_eliminationSpace (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have hTwoLeDepth : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := descend_one_depth_step hTwoLeDepth hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, hDepthBound, hS'⟩ := PolynomialElimination.decrement_depth_props h0 hTwoLeDepth hS
    obtain ⟨h, δ, hh, hδ, hDeltaLeKappa, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' hDepthBound hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right hDeltaLeKappa, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← depth_lift_frobenius_lift hle hDepthBound h, h2]
    exact derivative_ideal_le_of_mem hD (depth_lift_mem_derivative_ideal hle hb)

end ArithmeticCore.UniformSelection.ExplicitInequalities2
