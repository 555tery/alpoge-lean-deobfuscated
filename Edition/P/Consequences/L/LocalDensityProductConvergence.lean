/- Reading edition
Proves that the partial Euler products of local densities for an integer multivariate
polynomial converge to their infimum, since each factor lies in [0,1] so the products
decrease.
-/

module
public import P.Consequences.P.PowerFreeValueDensityReductions

public section

noncomputable section

namespace ArithmeticResults

open Finset Filter Topology

variable {n : ℕ}

private lemma card_residue_box2 (q : ℕ) :
    #(Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1)) = q ^ n := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]

private lemma root_count_mod_le_pow (F : MvPolynomial (Fin n) ℤ) (q : ℕ) :
    residueZeroCount F q ≤ q ^ n := by
  unfold residueZeroCount
  rw [← card_residue_box2 q]
  exact card_filter_le _ _

private lemma localFactor_le_one (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) :
    powerFreeLocalFactor2 F k p ≤ 1 := by
  unfold powerFreeLocalFactor2
  have : 0 ≤ (residueZeroCount F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n) := by positivity
  linarith

private lemma local_power_free_density_nonneg2 (F : MvPolynomial (Fin n) ℤ) (k : ℕ) {p : ℕ}
    (hp : p.Prime) : 0 ≤ powerFreeLocalFactor2 F k p := by
  unfold powerFreeLocalFactor2
  have hpos : (0 : ℝ) < (p : ℝ) ^ (k * n) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hle : (residueZeroCount F (p ^ k) : ℝ) ≤ (p : ℝ) ^ (k * n) := by
    have h := root_count_mod_le_pow F (p ^ k)
    rw [pow_mul]
    exact_mod_cast h
  rw [sub_nonneg, div_le_one hpos]
  exact hle

private lemma partial_power_free_density_nonneg (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    0 ≤ powerFreePartialProduct F k z :=
  prod_nonneg fun _ hp => local_power_free_density_nonneg2 F k (mem_filter.1 hp).2

private lemma partialProduct_succ_le (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) :
    powerFreePartialProduct F k (z + 1) ≤ powerFreePartialProduct F k z := by
  unfold powerFreePartialProduct
  rw [range_add_one (n := z + 1), filter_insert]
  split_ifs with h
  · rw [prod_insert (fun hm => by simp at hm)]
    exact mul_le_of_le_one_left (partial_power_free_density_nonneg F k z)
      (localFactor_le_one F k _)
  · exact le_rfl

theorem local_density_product_convergence : LocalDensityProductConvergence := by
  intro n F k
  exact tendsto_atTop_ciInf (antitone_nat_of_succ_le (partialProduct_succ_le F k))
    ⟨0, by rintro _ ⟨z, rfl⟩; exact partial_power_free_density_nonneg F k z⟩

end ArithmeticResults
