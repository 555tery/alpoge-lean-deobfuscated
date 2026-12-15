/- Reading edition
Builds Lagrange basis polynomials at the nodes 0,…,N−1 over ℚ, proves evaluation, degree
and coefficient-recovery identities, and derives linear inequalities a ≤ b from bounds
with sublinear or logarithmic error.
-/

module

public import Mathlib

@[expose] public section

open Finset Filter Topology Polynomial

namespace AuxiliaryTheory.Interpolation2

def branchSpace {N : ℕ} (ρ : Fin N) : ℚ := (ρ : ℕ)

theorem node_injective {N : ℕ} : Function.Injective (branchSpace (N := N)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

noncomputable def lagrangeBasis {N : ℕ} (j : Fin N) : ℚ[X] := Lagrange.basis univ branchSpace j

theorem eval_lagrange_basis_node {N : ℕ} (j k : Fin N) : (lagrangeBasis j).eval (branchSpace k) = if j = k then 1 else 0 := by
  split_ifs with h
  · exact h ▸ Lagrange.eval_basis_self node_injective.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne h (mem_univ k)

theorem natDegree_lagrange_basis_le {N : ℕ} (j : Fin N) : (lagrangeBasis j).natDegree ≤ N := by
  rw [lagrangeBasis, Lagrange.natDegree_basis node_injective.injOn (mem_univ j)]
  simp

theorem coeff_eq_sum_lagrange_evals {N : ℕ} (p : ℚ[X]) (hp : p.natDegree < N) (k : ℕ) :
    p.coeff k = ∑ ρ : Fin N, (lagrangeBasis ρ).coeff k * p.eval (branchSpace ρ) := by
  have hd : p.degree < (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  conv_lhs => rw [Lagrange.eq_interpolate node_injective.injOn hd]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun ρ _ => (coeff_C_mul _).trans (mul_comm _ _)

theorem sum_basis_coeff_mul_node_pow {N m : ℕ} (hm : m < N) (k : ℕ) :
    ∑ ρ : Fin N, (lagrangeBasis ρ).coeff k * branchSpace ρ ^ m = if k = m then 1 else 0 := by
  simpa [coeff_X_pow] using
    (coeff_eq_sum_lagrange_evals (X ^ m : ℚ[X]) (by rwa [natDegree_X_pow]) k).symm

theorem le_of_linear_const_bound {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hab))] at hn
  nlinarith [h n]

theorem le_of_mul_le_mul_add_log2 {a b G : ℝ} (D : ℕ) (hG : 0 ≤ G)
    (h : ∀ n : ℕ, n * a ≤ n * b + G * Real.log (D * n + 1)) : a ≤ b := by
  have hGDNonneg : 0 ≤ G * D := mul_nonneg hG D.cast_nonneg
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hGDMulDeltaLeEta⟩ : ∃ δ > 0, G * D * δ ≤ η :=
    ⟨η / (G * D + 1), div_pos hη (by linarith), by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith⟩
  have key : ∀ n : ℕ, n * a ≤ n * (b + G * D * δ) + G * (δ - Real.log δ) := by
    intro n
    have hl := Real.log_le_sub_one_of_pos (mul_pos hδ (by positivity : (0 : ℝ) < D * n + 1))
    rw [Real.log_mul hδ.ne' (by positivity)] at hl
    nlinarith [h n, mul_le_mul_of_nonneg_left hl hG]
  linarith [le_of_linear_const_bound key]

end AuxiliaryTheory.Interpolation2
