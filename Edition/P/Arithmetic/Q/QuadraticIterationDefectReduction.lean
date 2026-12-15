/- Reading edition
Combines simultaneous control of infinite places with height and radical estimates along
quadratic iterates to reduce the large defect problem to bounded inputs.
-/

import P.Arithmetic.A.AbcHeightStatementsAndReductions

noncomputable section
namespace ArithmeticCore.F
open NumberField Module

section
variable {F : Type} [Field F] [NumberField F]

private theorem ht_zero8 : StatementData.ht (0 : F) = 0 := by
  simp [StatementData.ht]

private theorem ht_one7 : StatementData.ht (1 : F) = 0 := by
  simp [StatementData.ht]

private theorem ht_neg_one2 : StatementData.ht (-1 : F) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_neg, Height.logHeight₁_one]

private theorem ne_zero_one_neg_one_of_five_le_ht (X : F) (h : 5 ≤ StatementData.ht X) : X ≠ 0 ∧ X ≠ 1 ∧ X ≠ -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · rw [ht_zero8] at h; norm_num at h
  · rw [ht_one7] at h; norm_num at h
  · rw [ht_neg_one2] at h; norm_num at h

private theorem embedding_quad_map (φ : F →+* ℂ) (X : F) : φ (energy X) = complexQuadMap (φ X) := by
  simp only [energy, complexQuadMap, map_div₀, map_mul, map_pow, map_add, map_one, map_ofNat]

private theorem embedding_quad_map_iterate (φ : F →+* ℂ) (k : ℕ) (X : F) : φ (energy^[k] X) = complexQuadMap^[k] (φ X) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', embedding_quad_map, ih]

private theorem card_infinite_place_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  have h := Fintype.card_le_of_surjective (fun φ : F →+* ℂ => InfinitePlace.mk φ)
    (fun w => ⟨w.embedding, InfinitePlace.mk_embedding w⟩)
  rwa [Embeddings.card] at h

private theorem exists_iterate_bounded_at_all_places (x : F) (hC : IterateReturnBound) : ∃ k ≤ finrank ℚ F, ∀ w : InfinitePlace F,
    ‖complexQuadMap^[k] (w.embedding x)‖ ≤ (2 : ℝ) * 16 ^ finrank ℚ F := by
  by_contra hNonzero
  push_neg at hNonzero
  choose g hg using fun i : Fin (finrank ℚ F + 1) => hNonzero (i : ℕ) (Nat.lt_succ_iff.mp i.isLt)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hij'
    have hValNe : (i : ℕ) ≠ (j : ℕ) := fun h => hij' (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    rcases Nat.lt_or_gt_of_ne hValNe with h | h
    · have h1 := hC (finrank ℚ F) ((g i).embedding x) i j h (by omega) (hg i)
      have h2 := hg j
      rw [← hij] at h2
      linarith
    · have h1 := hC (finrank ℚ F) ((g j).embedding x) j i h (by omega) (hg j)
      have h2 := hg i
      rw [hij] at h2
      linarith
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  have h2 := card_infinite_place_le_finrank (F := F)
  omega

end

private theorem two_mul_sixteen_pow_le_exp (d : ℕ) : (2 : ℝ) * 16 ^ d ≤ Real.exp (3 * d + 1) := by
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hSixteenLeExpThree : (16 : ℝ) ≤ Real.exp 3 := by
    have hExpOneLower : (2.7 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [Real.exp_one_pow]; norm_num
    rw [← h3]
    calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := by gcongr
  have h : Real.exp (3 * d + 1) = Real.exp 3 ^ d * Real.exp 1 := by
    rw [Real.exp_add, mul_comm (3 : ℝ), Real.exp_nat_mul]
  rw [h]
  calc (2 : ℝ) * 16 ^ d = 16 ^ d * 2 := by ring
    _ ≤ Real.exp 3 ^ d * Real.exp 1 := by gcongr

section
variable {F : Type} [Field F] [NumberField F]

private theorem iterate_height_and_defect_bounds (hH : QuadMapHeightComparison) (hN : QuadMapRadicalBound) (x : F) (hx : 5 ≤ StatementData.ht x) (k : ℕ) :
    5 ≤ StatementData.ht (energy^[k] x) ∧ StatementData.ht x ≤ StatementData.ht (energy^[k] x) ∧
    StatementData.ht (energy^[k] x) + 5 ≤ 2 ^ k * (StatementData.ht x + 5) ∧
    StatementData.ht x - StatementData.logarithmicRadical2 x - 7 * k ≤ StatementData.ht (energy^[k] x) - StatementData.logarithmicRadical2 (energy^[k] x) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero]
    exact ⟨hx, le_rfl, le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h5, hle, affine_height_linear_forms_le_add_const, hMemA4⟩ := ih
    obtain ⟨h0, h1, hm1⟩ := ne_zero_one_neg_one_of_five_le_ht _ h5
    have hHAtF := hH F _ hm1
    have hN' := hN F _ h0 h1 hm1
    rw [Function.iterate_succ_apply']
    push_cast
    refine ⟨by linarith [hHAtF.1], by linarith [hHAtF.1], ?_, by linarith [hHAtF.1, hN']⟩
    rw [pow_succ]
    linarith [hHAtF.2]

end

theorem large_defect_reduction : LargeDefectReduction := by
  unfold LargeDefectReduction Bounded2
  intro hH hN hC F _ _ x δ hDeltaPos hδ1 hDeltaBound hx
  obtain ⟨k, hk, hw⟩ := exists_iterate_bounded_at_all_places x hC
  obtain ⟨h5, hle, affine_height_linear_forms_le_add_const, hMemA4⟩ := iterate_height_and_defect_bounds hH hN x hx k
  obtain ⟨h0, h1, -⟩ := ne_zero_one_neg_one_of_five_le_ht _ h5
  refine ⟨energy^[k] x, h0, h1, ?_, hle, ?_⟩
  · intro w
    rw [← InfinitePlace.norm_embedding_eq w (energy^[k] x), embedding_quad_map_iterate]
    exact (hw w).trans (two_mul_sixteen_pow_le_exp _)
  · have hk' : (k : ℝ) ≤ finrank ℚ F := by exact_mod_cast hk
    have hx0 : 0 ≤ StatementData.ht x + 5 := by linarith
    have hTwoPowLeFinrank : (2 : ℝ) ^ k ≤ 2 ^ finrank ℚ F := pow_le_pow_right₀ (by norm_num) hk
    have hX : StatementData.ht (energy^[k] x) ≤ 2 ^ finrank ℚ F * (StatementData.ht x + 5) := by
      nlinarith [mul_le_mul_of_nonneg_right hTwoPowLeFinrank hx0]
    have hc : δ / 2 ^ (finrank ℚ F + 2) * StatementData.ht (energy^[k] x) ≤ δ * (StatementData.ht x + 5) / 4 := by
      calc δ / 2 ^ (finrank ℚ F + 2) * StatementData.ht (energy^[k] x)
          ≤ δ / 2 ^ (finrank ℚ F + 2) * (2 ^ finrank ℚ F * (StatementData.ht x + 5)) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = δ * (StatementData.ht x + 5) / 4 := by
            rw [pow_add]; field_simp <;> ring
    have hp : 0 ≤ δ * StatementData.ht x := mul_nonneg hDeltaPos (by linarith)
    nlinarith

end ArithmeticCore.F
