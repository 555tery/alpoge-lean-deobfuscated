/- Reading edition
Bounds the local height of a subspace using its intersection with the evaluation kernel,
its image and an error term for a coprime evaluation row.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalHeightBound2
variable {A : LocalExpansionData}

theorem log_house_eval_row_le {s : A.CoordPolynomial} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) (j : ℕ) (i : Fin (j + 1)) :
    logHouse (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1) () i) ≤ j * Real.log Q := by
  have hQGeOne : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hHouseQ : house ((Q : A.CoordPolynomial) : A.F) = Q := by
    rw [show ((Q : A.CoordPolynomial) : A.F) = ((Q : ℤ) : A.F) by push_cast; rfl, house_intCast]
    simp
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have key : house ((LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1) () i : A.CoordPolynomial) : A.F) ≤ (Q : ℝ) ^ j := by
    simp only [LocalModels.evalRow, map_mul, map_pow]
    calc house ((s : A.F) ^ (i : ℕ) * ((Q : A.CoordPolynomial) : A.F) ^ (j + 1 - 1 - i))
        ≤ house (s : A.F) ^ (i : ℕ) * house ((Q : A.CoordPolynomial) : A.F) ^ (j + 1 - 1 - i) :=
          (house_mul_le _ _).trans (mul_le_mul (house_pow _ _).le (house_pow _ _).le
            (house_nonneg _) (pow_nonneg (house_nonneg _) _))
      _ ≤ (Q : ℝ) ^ (i : ℕ) * (Q : ℝ) ^ (j - i) := by
          rw [hHouseQ, show j + 1 - 1 - (i : ℕ) = j - i by omega]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (house_nonneg _) hs _) (by positivity)
      _ = (Q : ℝ) ^ j := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [logHouse, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ hQGeOne) key)

theorem univariate_mul {ι κ μ : Type} [Fintype κ] (a : Matrix μ κ A.CoordPolynomial) (b : Matrix κ ι A.CoordPolynomial) :
    toFieldMatrix (a * b) = toFieldMatrix a * toFieldMatrix b :=
  Matrix.map_mul

theorem map_int_matrix_cast {ι κ : Type} (t : Matrix κ ι ℤ) : toFieldMatrix (intMatrixCast A.CoordPolynomial t) = intMatrixCast A.F t := by
  ext k i
  simp [intMatrixCast, toFieldMatrix]

theorem eval_row_zero_one_cast (e : ℕ) : LocalModels.evalRow ((0 : A.CoordPolynomial), (1 : A.CoordPolynomial)) e = intMatrixCast A.CoordPolynomial (LocalModels.evalRow ((0 : ℤ), (1 : ℤ)) e) := by
  ext k i
  simp [LocalModels.evalRow, intMatrixCast]

theorem local_height_le_kernel_add_image (hChangeBasis : EvalShiftChangeOfBasis) (hFiltration9 : PrescribedPairingFiltration A) {q : Nat.Primes} {n : A.X q}
    (hBound71 : A.B.IsStableUnderIntegers q n) {s : A.CoordPolynomial} {Q j : ℕ} (hc : IsCoprime s (Q : A.CoordPolynomial)) (S : A.M.Sub (Fin (j + 1)))
    (hfin : A.B.opDefect q (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) S ≠ ∞) :
    A.B.localHeight q S n ≤ A.B.localHeight q (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) (⊥ : A.M.Sub Unit)) n +
      A.B.localHeight q (S.map (toFieldMatrix (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1))) : A.M.Sub Unit) n +
      (A.B.opDefect q (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) S).toReal := by
  obtain ⟨m, m', hm⟩ := hChangeBasis A.CoordPolynomial s Q hc
  obtain ⟨hinv, hmSpec, -⟩ := hm (j + 1)
  set e₀ : Matrix Unit (Fin (j + 1)) ℤ := LocalModels.evalRow ((0 : ℤ), (1 : ℤ)) (j + 1)
  set t := LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)
  set S₁ : A.M.Sub (Fin (j + 1)) := S.map (toFieldMatrix (m (j + 1)))
  have ht' : t = intMatrixCast A.CoordPolynomial e₀ * m (j + 1) := by rw [hmSpec, eval_row_zero_one_cast]
  have htEq : toFieldMatrix t = intMatrixCast A.F e₀ * toFieldMatrix (m (j + 1)) := by rw [ht', univariate_mul, map_int_matrix_cast]
  have himage : (S.map (toFieldMatrix t) : A.M.Sub Unit) = S₁.map (intMatrixCast A.F e₀) := by
    rw [htEq, SubmoduleModel.Sub.map_map2]
  have hMapEq : (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : A.M.Sub Unit)).map (toFieldMatrix (m (j + 1))) =
      S₁ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit) := by
    rw [htEq, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap]
  have hS := hFiltration9.1.map_sub_of_mul_eq_one q (m (j + 1)) (m' (j + 1)) S n hinv hBound71
  have hK := hFiltration9.1.map_sub_of_mul_eq_one q (m (j + 1)) (m' (j + 1)) (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : A.M.Sub Unit)) n
    hinv hBound71
  rw [hMapEq] at hK
  rw [← hS, ← hK, himage]
  have hbot : A.B.placeImage q (⊥ : A.M.Sub Unit) = ⊥ := by rw [A.B.embeddingEq, (A.bracket2 q).lift_bot]
  have hOpEq : A.B.placeImage q (S₁ ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast A.F e₀) (⊥ : A.M.Sub Unit)) =
      A.B.placeImage q S₁ ⊓ SubmoduleModel.Sub.comap2 e₀ ⊥ := by
    rw [A.B.frobeniusLift_comap, hbot]
  have hle : (A.B.placeImage q S₁).map e₀ ≤ A.B.placeImage q (S₁.map (intMatrixCast A.F e₀)) := by
    have h := A.B.op_sub q (intMatrixCast A.CoordPolynomial e₀) S₁
    rwa [A.B.op_intMatrix, map_int_matrix_cast] at h
  have hOpLe : A.B.op q t (A.B.placeImage q S) ≤ (A.B.placeImage q S₁).map e₀ := by
    rw [ht', A.B.op_mul, A.B.op_intMatrix]
    exact SubmoduleModel.Sub.map_mono2 _ (A.B.op_sub q _ S)
  have hrel : (A.bracket2 q).T.rel (A.B.placeImage q (S₁.map (intMatrixCast A.F e₀))) ((A.B.placeImage q S₁).map e₀) ≤
      A.B.opDefect q t S := by
    rw [ArithmeticModel2.opDefect, himage]
    exact MeasuredSystem2.rel_anti_right _ _ hOpLe
  have hClosed := Closed2.heightAt_le_kernel_add e₀ (A.B.pure2 q S₁).1 (hOpEq ▸ (A.B.pure2 q _).1)
    (A.B.pure2 q (S₁.map (intMatrixCast A.F e₀))).1 hle (ne_top_of_le_ne_top hfin hrel) n.pt.2
  simp only [ArithmeticModel2.localHeight]
  rw [hOpEq]
  linarith [ENNReal.toReal_mono hfin hrel]

end LocalHeightBound2

open LocalHeightBound2 in
theorem local_height_bound : LocalHeightBound2 := by
  intro hChangeBasis A q n s Q j S 𝔓 hFiltration9 hBound71 hQ hc hs hSmall hq t
  obtain ⟨hFinite, hvol⟩ := hFiltration9.2 t S (j * Real.log Q) (insert q 𝔓) hSmall
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg Q)) fun _ i => log_house_eval_row_le hQ hs j i
  rw [Finset.sum_insert hq] at hvol
  have hb := local_height_le_kernel_add_image hChangeBasis hFiltration9 hBound71 hc S (hFinite q)
  have hlg : FiniteRankModel.size2 (S.map (toFieldMatrix t) : A.M.Sub Unit) ≤ 1 := by
    have h := FiniteRankModel.dim_strictMono.monotone (le_top : (S.map (toFieldMatrix t) : A.M.Sub Unit) ≤ ⊤)
    rwa [FiniteRankModel.dim_top, Fintype.card_unit, Nat.cast_one, one_mul, A.mass2] at h
  have hNonneg : 0 ≤ degreeErrorConstant2 A.F := by unfold degreeErrorConstant2; positivity
  have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hb hlq
  have h2 := mul_le_of_le_one_left hNonneg hlg
  simp only [Fintype.card_fin, Fintype.card_unit] at hvol
  simp only [degreeWithLocalHeight, degreeMapError]
  push_cast at hvol ⊢
  nlinarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
