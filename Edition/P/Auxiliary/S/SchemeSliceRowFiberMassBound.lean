/- Reading edition
Combines weighted joint-count estimates with the scheme slice entry formula to bound
absolute sums over every fixed row coordinate using one admissible pair of words.
-/

module

public import P.Auxiliary.S.SchemeSlicePermutationSymmetries

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : Scheme2 BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

abbrev entryAbs (s : Scheme2 BinaryIndex ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem row_fiber_sum_le_of_prod_bound {M : ℝ} (hMNonneg5 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, AdmissibleIndexWords s τ r i) → ∑ i ∈ U, ∏ k, entryAbs s (r k) (i k) ≤ M)
    (a : Fin n → SchemeAlphabet ρ κ I j) (W : Finset (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j)) (hW :
        ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(typeModel s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, typeModel s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, hx0Prop⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx0Prop
  let U : Finset (Fin n → κ) := {i | AdmissibleIndexWords s τ r i}
  have hU (i) (hi : i ∈ U) : AdmissibleIndexWords s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(typeModel s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => int_matrix_ext_of_mod_mul_vec s E r i ω, |(typeModel s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := exists_admissible_of_apply_ne_zero (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := row_assignment_eq_imp ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, entryAbs s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (column_assignment_eq_imp (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).slice_apply_eq_prod, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem exists_joint_type_row_fiber_bound (hn : 0 < n) (h : typeModel s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), AdmissibleIndexWords s τ r₀ i₀ ∧ ∀ (a : Fin n → SchemeAlphabet ρ κ I j)
      (W : Finset (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(typeModel s I E j n τ x : ℝ)| ≤
        Real.exp (weightedConditionalEntropy (entryAbs s) n (jointMultiplicity r₀ i₀) + Fintype.card ρ *
            Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := exists_admissible_of_slice_ne_zero h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => AdmissibleIndexWords s τ p.1 p.2)
    (fun p => weightedConditionalEntropy (entryAbs s) n (jointMultiplicity p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, row_fiber_sum_le_of_prod_bound (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sum_le_of_joint_count_fiber_bound r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sum_prod_le_exp_weighted_entropy (entryAbs s) hn r (jointMultiplicity r i) _ (fun i' hi' =>
      (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end AuxiliaryTheory.PlanarValuation.SchemeSliceEstimates
