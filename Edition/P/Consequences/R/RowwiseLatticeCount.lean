/- Reading edition
Decomposes the lattice count of curves with bounded discriminant and |A|³ ≤ Z into a sum
over integer rows A, then combines per-row errors to compare with the region volume.
-/

module
public import P.Consequences.D.DiscriminantLatticeCountReductions

public section

namespace ArithmeticResults.DiscriminantCounting

open MeasureTheory

private lemma abs_cube_le_iff_mem_Icc {Z : ℝ} (hDataZ : 0 ≤ Z) (A : ℤ) :
    ((|A| ^ 3 : ℤ) : ℝ) ≤ Z ↔
      A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ) := by
  rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Nat.cast_le,
    Nat.le_floor_iff (by positivity), one_div,
    Real.le_rpow_inv_iff_of_pos (by positivity) hDataZ (by norm_num)]
  norm_num

private lemma ncard_box_eq_sum_rows {σ : ℤ} {X Z : ℝ} (hDataZ : 0 ≤ Z)
    (hfin : (truncatedDiscriminantLattice σ X Z).Finite) :
    (truncatedDiscriminantLattice σ X Z).ncard =
      ∑ A ∈ Finset.Icc (-(⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ)) (⌊Z ^ ((1 : ℝ) / 3)⌋₊ : ℤ),
        {B : ℤ | 0 < σ * discriminantForm A B ∧ ((σ * discriminantForm A B : ℤ) : ℝ) ≤ X}.ncard := by
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise (f := Prod.fst)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Set.ncard_coe_finset]
    conv_rhs => rw [← Set.ncard_image_of_injective _ (Prod.mk_right_injective A)]
    refine congrArg Set.ncard ?_
    ext ⟨a, b⟩
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, truncatedDiscriminantLattice, Set.mem_ofPred_eq,
      Set.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h₁, h₂, -⟩, rfl⟩
      exact ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
    · rintro ⟨b, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨⟨h₁, h₂, (abs_cube_le_iff_mem_Icc hDataZ _).2 hA⟩, rfl⟩
  · intro q hq
    exact (abs_cube_le_iff_mem_Icc hDataZ q.1).1 (hfin.mem_toFinset.1 hq).2.2

theorem box_count_from_row_counts : LatticeEstimateFromSlices := by
  intro hVectorCard hSumAux truncatedSupportFiber σ hσ X Z hX hDataZ
  set N := ⌊Z ^ ((1 : ℝ) / 3)⌋₊
  have hrows : |∑ A ∈ Finset.Icc (-(N : ℤ)) N,
      (({B : ℤ | 0 < σ * discriminantForm A B ∧ ((σ * discriminantForm A B : ℤ) : ℝ) ≤ X}.ncard : ℕ) : ℝ) -
        ∑ A ∈ Finset.Icc (-(N : ℤ)) N, verticalSliceLength σ X A| ≤ 2 * (2 * N + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun A _ => (hVectorCard σ hσ X (by linarith) A).2).trans ?_
    have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    simp only [Finset.sum_const, Int.card_Icc, hcard, nsmul_eq_mul]
    push_cast
    linarith
  have hN : (N : ℝ) ≤ Z ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hFirst2 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow hDataZ (by norm_num)
  have hXZero2 : 0 ≤ X ^ ((1 : ℝ) / 2) := by positivity
  rw [ncard_box_eq_sum_rows (by linarith) (truncatedSupportFiber σ X Z), Nat.cast_sum]
  refine (abs_sub_le _ (∑ A ∈ Finset.Icc (-(N : ℤ)) N, verticalSliceLength σ X A) _).trans ?_
  linarith [hSumAux σ hσ X Z hX hDataZ]

end ArithmeticResults.DiscriminantCounting
