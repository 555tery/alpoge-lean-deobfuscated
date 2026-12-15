/- Reading edition
Rewrites local valuation contributions and compares the heights of x and 1 − x to assemble
the height average estimate.
-/

module
public import P.Arithmetic.L.LocalRatioDeterminantHeightAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
open NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.PolyNorms

namespace HeightAverageAssembly

theorem local_valuation_contribution_eq {L : Type} [Field L] (v : L → ℝ) (y : L) :
    localContribution v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold localContribution
  linarith

theorem normalized_ord_eq_zero_of_valuation_eq_one {L : Type} [Field L] [NumberField L] (w : pairConsistencyIndicator L) (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : normalizedValue2 w q y = 0 := by
  simp [normalizedValue2, ord2, h]

theorem height_le_height_one_sub_add_log_two2 {F : Type} [Field F] [NumberField F] (x : F) :
    StatementData.ht x ≤ StatementData.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold StatementData.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end HeightAverageAssembly

open HeightAverageAssembly in
theorem height_average_assembly : HeightAverageAssembly := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have hSigmaXNe : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw hSigmaXNe
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold galoisLocalAverage at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [local_valuation_contribution_eq, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (normalizedValue2 (w q) q (g (σ x))) * Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, normalizedValue2 (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hq2
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [normalized_ord_eq_zero_of_valuation_eq_one _ _ (hS q hq2 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, max (normalizedValue2 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (normalizedValue2 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hq2
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [normalized_ord_eq_zero_of_valuation_eq_one _ _ (hS q hq2 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, (normalizedValue2 (w q) q (g (σ x)) + max (normalizedValue2 (w q) q (1 - g (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L, (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, normalizedValue2 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (normalizedValue2 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, normalizedValue2 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [height_le_height_one_sub_add_log_two2 x]

end ArithmeticCore.ExtendedVars.PrimeDefects.InvariantTangentHeightBound
