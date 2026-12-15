/- Reading edition
Constructs a growth function dominating the original bound and uses monotonicity to
preserve the nonzero Witt vanishing estimate.
-/

import P.NumberFields.E.ExplicitHeightReductionStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open ArithmeticCore.V ArithmeticCore.NumberFields NumberField

namespace PrimeSelectionGrowthOfVanishing

theorem nonzero_witt_vanishing_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : nonzeroWittVanishing F ι κ n s k Q J) (hQ : Q ≤ Q₁) : nonzeroWittVanishing F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (HeightElimination.logHouse_nonneg2 _)).trans ((h2 i).1.2 a)

theorem is_growth_function_imported_base_bound2 (B : ℕ → ℕ) : Vojta.Good (importedBaseBound B) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold importedBaseBound
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem le_imported_base_bound (B : ℕ → ℕ) (k : ℕ) : B k ≤ importedBaseBound B k := by
  unfold importedBaseBound
  exact (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ k)).trans
    (Nat.le_add_left _ _)

end PrimeSelectionGrowthOfVanishing

open PrimeSelectionGrowthOfVanishing in
theorem baseBound_properties : PrimeSelectionGrowthOfVanishing := by
  intro hL B hB
  refine ⟨is_growth_function_imported_base_bound2 B, ?_⟩
  intro F _ _ ι κ _ _ n s k J h1 h2 h3 h4 h5 hHyp
  have hk := le_imported_base_bound B k
  exact nonzero_witt_vanishing_mono (hB F ι κ n s k J h1 h2 h3 h4 h5 (((hL F).2.1 _ _ hk).trans hHyp)) hk

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
