/- Reading edition
Iterates a bound for repeated submodules and estimates a geometric sum to prove that the
associated expression involving matrix costs and binary entropies is nonpositive.
-/

module

public import P.Auxiliary.C.ConeBoundsAndFiniteWitnesses
import P.Auxiliary.B.BoundPredicateRearrangements

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel}

structure SubmoduleIterationData (A : ArithmeticModel) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂]
    [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.Generated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.basicSubs
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  reindex_block_sum : perm_matrix e (blockSum2 (blockSum2 (sharp_inequalities_and_all_degrees
      (commutant_bound_of_pow_sub g S)) (flat (commutant_bound_of_pow_sub g S)))
      (LocalModels.productSub U)) = blockSum2 S T

namespace SubmoduleIterationData
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : SubmoduleIterationData A ι κ₁ κ₂ μ θ)
def auxiliary_structure_of_components : ℝ := A.tau2 c.g c.S + A.tau2 (projLeft κ₁ κ₂)
    (commutant_bound_of_pow_sub c.g c.S) - FiniteRankModel.size2 c.S * c.r - logRowSupport c.g -
  ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j))
theorem discretize (q N : ℕ) {α s : ℝ} (h : A.HasConeLowerBound (replicate2 N c.S) (α - c.r) s) :
    A.HasConeLowerBound (replicate2 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FiniteRankModel.size2 c.S) + q * (s - N * ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j))) +
        (q + 1) * N * (A.tau2 c.g c.S + A.tau2 (projLeft κ₁ κ₂) (commutant_bound_of_pow_sub c.g c.S) - logRowSupport c.g)) := by
  have hw : A.Generated (commutant_bound_of_pow_sub c.g c.S) := generated_map _ c.word
  have hl := (MassReindexing.mass_flat_add_mass_complement (commutant_bound_of_pow_sub c.g c.S)).trans
      (MassReindexing.mass_intMap_of_injective c.inj c.S)
  have hmid := MassReindexing.hasBound_sub_binEntropy c.steps ⟨c.e, c.reindex_block_sum⟩ hl N h
  rw [← MassReindexing.flat_replicateSum, ← MassReindexing.projection_replicateSum] at hmid
  have hMidStep := MassReindexing.hasBound_replicate_succ (MassReindexing.generated_replicateSum N hw) hmid q
  rw [MassReindexing.tau_projection_replicateSum N hw, ← (MassReindexing.equivBasis_replicate_replicateSum N _).mass_eq,
      MassReindexing.mass_copies, MassReindexing.mass_intMap_of_injective c.inj] at hMidStep
  have e := ((MassReindexing.equivBasis_replicate_replicateSum N (commutant_bound_of_pow_sub c.g c.S)).symm.replicate2
      (q + 1)).trans (MassReindexing.copies_copies_reindex _ _ _)
  refine (MassReindexing.hasBound_replicate_of_map c.inj c.word c.bound _ (e.has_bound hMidStep)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem geometric_weight_sum_succ (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem geometric_weight_sum_lower_bound {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLPos : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hLPos]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos hLPos k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem iterate_bound_of_nonneg_gain (hc : 0 ≤ c.auxiliary_structure_of_components) (L : ℕ) (hL : 1 ≤ L) (k :
    ℕ) (α : ℝ) : A.HasConeLowerBound (replicate2 (L ^ k) c.S) α
    (α * (L ^ k * FiniteRankModel.size2 c.S) + c.auxiliary_structure_of_components * ∑ j ∈ Finset.range k,
        ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (HasConeLowerBound.self2 _ α).mono (by rw [MassReindexing.mass_copies]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, geometric_weight_sum_succ]
    refine (c.discretize q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (FiniteRankModel.size2 (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => MassReindexing.binEntropy_mass_nonneg _)
    unfold auxiliary_structure_of_components
    push_cast
    rw [pow_succ]
    linarith

theorem iteration_gain_nonpos : c.auxiliary_structure_of_components ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.auxiliary_structure_of_components := not_le.1 hpos
  obtain ⟨B, hB⟩ := exists_upper_bound_of_generated c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.auxiliary_structure_of_components))
  have hKPos : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have hTwoBLt : 2 * B < k * c.auxiliary_structure_of_components := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.iterate_bound_of_nonneg_gain hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (geometric_weight_sum_lower_bound hKPos (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end SubmoduleIterationData

end ArithmeticModel
end AuxiliaryTheory
