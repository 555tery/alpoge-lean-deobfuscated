/- Reading edition
Bounds coefficients of products of Lagrange basis divisors at integer nodes and deduces an
explicit polynomial-power bound on the Lagrange coefficient constant, then an iterate
bound.
-/

module
public import P.Arithmetic.B.BranchSpaceInverseSeparation
public import P.Arithmetic.G.GrowthIterateCardinalityBounds

@[expose] public section

noncomputable section

open Polynomial
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem basis_divisor_mul_coeff_le {Q : ℂ[X]} {M A : ℝ} {x y : ℂ} (hQ : ∀ n, ‖Q.coeff n‖ ≤ M)
    (hy : ‖y‖ ≤ 1) (hA : ‖(x - y)⁻¹‖ ≤ A) (n : ℕ) :
    ‖(Lagrange.basisDivisor x y * Q).coeff n‖ ≤ 2 * A * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hQ 0)
  have hNonneg : 0 ≤ A := (norm_nonneg _).trans hA
  have hX : ‖(X * Q).coeff n‖ ≤ M := by
    rcases n with _ | n
    · simpa [coeff_X_mul_zero] using hM
    · rw [coeff_X_mul]; exact hQ n
  have hC : ‖y * Q.coeff n‖ ≤ M := by
    rw [norm_mul]
    exact (mul_le_mul hy (hQ n) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hLin2 : ‖((X - C y) * Q).coeff n‖ ≤ 2 * M := by
    rw [sub_mul, coeff_sub, coeff_C_mul]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [Lagrange.basisDivisor, mul_assoc, coeff_C_mul, norm_mul]
  calc ‖(x - y)⁻¹‖ * ‖((X - C y) * Q).coeff n‖ ≤ A * (2 * M) :=
        mul_le_mul hA hLin2 (norm_nonneg _) hNonneg
    _ = 2 * A * M := by ring

private theorem prod_basis_divisor_coeff_le {D j : ℕ} (hj : j ≤ D) (t : Finset ℕ)
    (ht : ∀ k ∈ t, k ≤ D ∧ k ≠ j) (n : ℕ) :
    ‖(∏ k ∈ t, Lagrange.basisDivisor (scaledLiouvilleFraction j) (scaledLiouvilleFraction k)).coeff n‖ ≤ (8 * ((D :
        ℝ) + 1) ^ 2) ^ t.card := by
  induction t using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    have hat := ht a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    refine (basis_divisor_mul_coeff_le (fun m => ih (fun k hk => ht k (Finset.mem_insert_of_mem hk)) m)
      (norm_node_le_one a) (norm_inv_branch_space_sub_le hj hat.1 hat.2.symm) n).trans (le_of_eq ?_)
    ring

theorem lagrange_coeff_constant_le (D : ℕ) : lagrangeCoeffConstant D ≤ 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
  have hb : ∀ j ∈ Finset.range (D + 1), ∀ i,
      ‖(Lagrange.basis (Finset.range (D + 1)) scaledLiouvilleFraction j).coeff i‖ ≤ (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
    intro j hj i
    have hj' : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have key := prod_basis_divisor_coeff_le hj' ((Finset.range (D + 1)).erase j)
      (fun k hk => ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hk)),
        Finset.ne_of_mem_erase hk⟩) i
    rwa [Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel] at key
  rw [lagrangeCoeffConstant]
  calc 1 + ∑ j ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
        ‖(Lagrange.basis (Finset.range (D + 1)) scaledLiouvilleFraction j).coeff i‖
      ≤ 1 + ∑ _j ∈ Finset.range (D + 1), ∑ _i ∈ Finset.range (D + 1), (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        gcongr with j hj i _
        exact hb j hj i
    _ = 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem lagrange_coeff_constant_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b D : ℕ} (hD : D ≤ G^[i] b) :
    lagrangeCoeffConstant D ≤ (G^[i + 10] b : ℕ) := by
  have h1 : D + 1 ≤ G^[i + 1] b := hG.add_one_le_iterate_succ hD
  have h2 : (D + 1) * (D + 1) ≤ G^[i + 2] b := hG.val_prod_le_add h1 h1
  have hAuxBound : 8 ≤ G^[i + 2] b := hG.le_iterate_add_two_of_le_thousand2 (by norm_num)
  have h3 : 8 * ((D + 1) * (D + 1)) ≤ G^[i + 3] b := hG.val_prod_le_add hAuxBound h2
  have h4 : (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 4] b := hG.twice_pow_le h3 (hG.up hD (by omega))
  have h5 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D ≤ G^[i + 5] b :=
    hG.val_prod_le_add (hG.up h2 (by omega)) h4
  have h6 : (D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 ≤ G^[i + 10] b :=
    hG.up (hG.add_one_le_iterate_succ h5) (by omega)
  refine (lagrange_coeff_constant_le D).trans ?_
  calc 1 + ((D : ℝ) + 1) ^ 2 * (8 * ((D : ℝ) + 1) ^ 2) ^ D
      = (((D + 1) * (D + 1) * (8 * ((D + 1) * (D + 1))) ^ D + 1 : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (G^[i + 10] b : ℕ) := Nat.cast_le.mpr h6

end ArithmeticCore.FrobeniusProjectiveFiltration
