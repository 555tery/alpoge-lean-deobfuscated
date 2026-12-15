/- Reading edition
Derives the integer vanishing reduction from the existence of finite lists of well-formed
rule systems whose valid integer assignments imply Witt vanishing under the rule
inequalities.
-/

import P.Arithmetic.I.IntegerVanishingAndConstraintSpaces

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

theorem one_le_imported_constant_size (k : ℕ) : 1 ≤ importedConstantSizeC k := Nat.one_le_two_pow

def FiniteRuleSystemVanishingReduction (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) : Prop :=
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List RuleSystem, (∀ T ∈ 𝒯, T.WellFormed ∧ k < T.k ∧ T.k ≤ importedConstantSizeC k) ∧
      ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
        (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J →
            arithmeticHypotheses s k ((Q + 1) * importedConstantSizeC k) J z ρ u g τ γ →
        ∃ T ∈ 𝒯, ∃ y : T.V → T.ι → ℤ, T.Val Q J y ∧
          ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), T.k < p → T.k ≤ N → N ^ 3 ≤ p →
            T.rulesInequality p N y (fun v l => integerLogHeight (y v l) / J) → wittVanishingCondition n s k p z ρ u g τ γ

theorem integer_vanishing_of_finite_systems (h : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    FiniteRuleSystemVanishingReduction ι κ φ n s k) :
    IntegerVanishingReduction importedConstantSizeC := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 hInputCondition
  obtain ⟨𝒯, hwf, hTreeSpec⟩ := h ι κ φ n s k h1 h2 h3 h4 h5 hInputCondition
  refine ⟨𝒯, fun T hT => ⟨(hwf T hT).1, (hwf T hT).2.2⟩, fun J₀ Q hH => ?_⟩
  intro J z ρ u g τ γ M hJBound hz hρ hu hM hFinalCondition
  have hOneLeConstantSize := one_le_imported_constant_size k
  have hJZeroLeScaled : J₀ ≤ (J₀ + Q + 1) * importedConstantSizeC k := by
    have := Nat.le_mul_of_pos_right (J₀ + Q + 1) hOneLeConstantSize
    omega
  have hQSuccMulLeScaled : (Q + 1) * importedConstantSizeC k ≤ (J₀ + Q + 1) * importedConstantSizeC k := Nat.mul_le_mul_right _ (by omega)
  have hBaseJLeJ : (J₀ : ℝ) ≤ J := le_trans (by exact_mod_cast hJZeroLeScaled) hJBound
  have hScaledSuccQLeJ : (((Q + 1) * importedConstantSizeC k : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast hQSuccMulLeScaled) hJBound
  have hJNonneg2 : (0 : ℝ) ≤ J := le_trans (by positivity) hScaledSuccQLeJ
  obtain ⟨T, hT, y, hV, hK⟩ := hTreeSpec Q J z ρ u g τ γ hScaledSuccQLeJ ⟨hz, hρ, hu⟩
  obtain ⟨_, hTreeBound, _⟩ := hwf T hT
  have hLogHeightLeKJ : integerLogHeight M ≤ T.k * J :=
    le_trans hFinalCondition (mul_le_mul_of_nonneg_right (by exact_mod_cast hTreeBound.le) hJNonneg2)
  obtain ⟨p, hp, N, hNSpec, hNConstraint, hN, hWitnessBound, hr⟩ := hH T hT J hBaseJLeJ y hV M hM hLogHeightLeKJ
  exact ⟨p, hp, hNSpec, lt_trans hTreeBound hNConstraint, hK p N hNConstraint hN hWitnessBound hr⟩

end ArithmeticCore.ConstantTuple2
