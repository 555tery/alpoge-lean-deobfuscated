/- Reading edition
Uses block matrix identities and a dimension criterion for surjectivity to bound the
adjusted degree of an intersection with a matrix preimage from below.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.R.RestrictedHeightEstimates
import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix
variable {A : ArithmeticModel} (d : DegreeTheory A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_fromCols_right_one : intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (intMatrixCast ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem cast_fromCols_one_zero : intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem evalGraphClosure (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    commutant_bound_of_pow_sub (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (nsmul_eq_zero_of_mem_kernel
        (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) =
            Γ ⊓ S.comap2 (intMatrixCast ℚ r) ∧
      nsmul_eq_zero_of_mem_kernel (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (nsmul_eq_zero_of_mem_kernel
          (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)) = ⊥ := by
  have hMemIff : ∀ {x}, x ∈ (nsmul_eq_zero_of_mem_kernel (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        act2 A.M.W (intMatrixCast ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [nsmul_eq_zero_of_mem_kernel, cast_fromCols_right_one, mem_inf2, mem_prod2, mem_comap2, mem_bot2,
        arithmeticAction_fromCols, arithmeticAction_one_apply,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, act2 A.M.W (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [cast_fromCols_one_zero, arithmeticAction_fromCols, arithmeticAction_one_apply, arithmeticAction_zero_apply, add_zero]
  refine ⟨ext2 fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => mem_bot2.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := hMemIff.1 hx
    rw [fst]
    exact ⟨h₁, mem_comap2.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-act2 A.M.W (intMatrixCast ℚ r) y), hMemIff.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ mem_bot2.1 (mem_comap2.1 hx.2)
    have h₂ := (hMemIff.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem map_fromCols_eq_top_of_dim (h : FiniteRankModel.size2 Γ + FiniteRankModel.size2 S =
    FiniteRankModel.size2 (Γ ⊓ S.comap2 (intMatrixCast ℚ r)) + Fintype.card κ) :
    commutant_bound_of_pow_sub (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S) = ⊤ := by
  have h₁ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (fromCols r (1 : Matrix κ κ ℤ))) (blockSum2 Γ S)
  have h₂ := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (nsmul_eq_zero_of_mem_kernel (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S))
  have e₁ := congrArg FiniteRankModel.size2 (evalGraphClosure r Γ S).1
  have e₂ := congrArg FiniteRankModel.size2 (evalGraphClosure r Γ S).2
  rw [FiniteRankModel.dim_bot] at e₂
  rw [FiniteRankModel.dim_sum] at h₁
  refine FiniteRankModel.eq_of_le_of_dim_le le_top ?_
  rw [FiniteRankModel.dim_top, A.mass]
  linarith

theorem adjustedDegree_inf_comap_ge (ν : LocalPointData A) (hΓ : A.Generated Γ) (hS : A.Generated S)
    (top : commutant_bound_of_pow_sub (fromCols r (1 : Matrix κ κ ℤ)) (blockSum2 Γ S) = ⊤) (s : Finset Nat.Primes)
        (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.adjustedDegree2 ν Γ + d.adjustedDegree2 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (fromCols r (1 :
        Matrix κ κ ℤ)) (blockSum2 Γ S) +
        FiniteRankModel.size2 S * Real.log q - d.rationalVolume (blockSum2 Γ S) (fromCols (intMatrixCast ℚ r) (q • 1)) -
        sizeLogCost (Fintype.card ι + Fintype.card κ) ≤ d.adjustedDegree2 ν (Γ ⊓ S.comap2 (intMatrixCast ℚ r)) := by
  have hsum := generated_direct_sum hΓ hS
  have hK := generated_inf_ker (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.adjustedDegree_add_defects_le_volume ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.adjustedDegree_add_defects_le_volume ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.degree_scaleCols_add_eq hΓ hS (intMatrixCast ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.height_fst_le (generated_inf hsum (generated_comap (fromCols (intMatrixCast ℚ r) (q • (1 : Matrix κ κ ℚ))) generated_bot))
  rw [top, d.adjustedDegree_top, d.adjustedDegree_blockSum ν hΓ hS, ← d.rationalVolume_intMatrixCast hsum, cast_fromCols_right_one] at h₁
  rw [(evalGraphClosure r Γ S).1, (evalGraphClosure r Γ S).2, d.adjustedDegree_bot, Finset.sum_empty,
      ← d.rationalVolume_intMatrixCast hK, cast_fromCols_one_zero] at h₂
  rw [SubmoduleModel.Sub.map_one2, abs_of_pos (Rat.cast_pos.2 hq), ← cast_fromCols_right_one] at scale
  rw [← cast_fromCols_right_one] at h₁
  linarith

end FourPointHeights
end AuxiliaryTheory
