/- Reading edition
Proves that the base bound built from two sequences is monotone and grows at least like
(k+2)^(k+2), bounds its terms, and derives the full prime selection package.
-/

module

public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection

public section

namespace ArithmeticCore.V.Vojta
open NumberField

namespace PrimeSelectionGrowthOfVanishing

theorem number_field_prime_selection_bound_mono {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : NumberFieldPrimeSelectionBound d ι κ n s k J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
        NumberFieldPrimeSelectionBound d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 h6 h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 hIndexJ).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 h6 h7

theorem is_growth_function_imported_base_bound (B importedBlockSize : ℕ → ℕ) : Good (importedBaseBound B importedBlockSize) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold importedBaseBound
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem term_le_baseBound2 (B importedBlockSize : ℕ → ℕ) (k : ℕ) :
    (B (importedBlockSize k) + 1) * (importedBlockSize k + 1) ≤ importedBaseBound B importedBlockSize k := by
  unfold importedBaseBound
  exact (Finset.single_le_sum (f := fun j => (B (importedBlockSize j) + 1) * (importedBlockSize j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end PrimeSelectionGrowthOfVanishing

open PrimeSelectionGrowthOfVanishing in
theorem baseBound_properties : PrimeSelectionGrowthOfVanishing := by
  intro B importedBlockSize hB hO
  refine ⟨is_growth_function_imported_base_bound B importedBlockSize, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 h6
  have hk : k * k ≤ importedBlockSize k := by simpa [sq] using hO.1 k
  have hKLe : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (importedBlockSize k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := term_le_baseBound2 B importedBlockSize k
  have hIndexJ : B (importedBlockSize k) ≤ importedBaseBound B importedBlockSize k := le_trans (by nlinarith) hT
  have hQ : (B (importedBlockSize k) + 1) * importedBlockSize k ≤ importedBaseBound B importedBlockSize k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact number_field_prime_selection_bound_mono (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 h6 (hC.mono hIndexJ le_rfl)) le_rfl hQ

end ArithmeticCore.V.Vojta
