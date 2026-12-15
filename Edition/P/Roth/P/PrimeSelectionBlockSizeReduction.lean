/- Reading edition
Proves monotonicity of the number field prime selection bound in its threshold parameters
and combines block-size growth with an auxiliary bound to establish a composite
prime-selection estimate.
-/

module
public import P.Roth.U.UniformPrimeSelectionConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField ArithmeticCore

theorem number_field_prime_selection_bound_mono2 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : NumberFieldPrimeSelectionBound d ι κ n s k J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
        NumberFieldPrimeSelectionBound d ι κ n s k J₁ Q₁ := by
  intro F _ _ hF J z ρ u g τ γ M hJ' hD hz hρ hu hM hMk
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hD0 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    have h2 : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h1
    linarith [Real.log_nonneg h2]
  exact h F hF J z ρ u g τ γ M ((Nat.cast_le.2 hIndexJ).trans hJ')
    ((mul_le_mul_of_nonneg_right hQ' hD0).trans hD) hz
    (fun i => ⟨(hρ i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((hρ i).2.1 a), (hρ i).2.2⟩) hu hM hMk

theorem prime_selection_of_integer_vanishing : PrimeSelectionOfIntegerVanishing := by
  intro B growthFn hB hO d ι κ _ _ n s k h1 h2 h3 h4 h5 hFinalBound
  have hsq : k * k ≤ growthFn k := by rw [← pow_two]; exact hO.1 k
  have hKLeGrowth : k ≤ growthFn k := le_trans (Nat.le_mul_self k) hsq
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (growthFn k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hsq)
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hsq)
    (by rw [Fintype.card_unit]; omega) h4 (h5.trans hKLeGrowth) (hFinalBound.trans hKLeGrowth)
  refine number_field_prime_selection_bound_mono2 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 hFinalBound hC) ?_ ?_
  · unfold blockPrimeSelectionBound
    nlinarith [Nat.zero_le (B (growthFn k)), Nat.zero_le (growthFn k)]
  · unfold blockPrimeSelectionBound
    nlinarith [Nat.zero_le (B (growthFn k)), Nat.zero_le (growthFn k)]

end ArithmeticCore.Roth2.Subspace2
