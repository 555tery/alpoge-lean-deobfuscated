/- Reading edition
Decomposes interlacing row weights into depth weights and a remainder equal on paired
rows, then combines interpolation witnesses to derive the row Gram bound.
-/

import P.NumberFields.R.RowGramBoundByScaledDepthWitnessesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields

namespace RowGramBoundOfDepthReduction

variable {n : ℕ} {σ B : Type}

theorem tail_sum_eq_add_tail_sum_succ (a : Fin n → ℝ≥0) (i : Fin n) : level2 a i = a i + level2 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hNe : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [level2, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem eq_zero_of_le_index (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : level2 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def rowTailGap (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  level2 (fun j => a (top β, j)) l - level2 (fun j => a (bot β, j)) l

def weightedAdjacentPairSum [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem depth_sum_top_eq_tail_gap (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : weightedAdjacentPairSum top bot a (top β, i) = rowTailGap top bot a β i := by
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [adjacentPairWeights]
  · rintro ⟨β', j⟩ _ hNonzero
    simp only [adjacentPairWeights]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNonzero (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem depth_sum_bot_eq_next_tail_gap (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : weightedAdjacentPairSum top bot a (bot β, i) = rowTailGap top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hProdEq : ∀ x : B × Fin n, rowTailGap top bot a x.1 x.2 * adjacentPairWeights (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then rowTailGap top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [adjacentPairWeights]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [hProdEq]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNonzero
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNonzero (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, rowTailGap, eq_zero_of_le_index _ (by omega), eq_zero_of_le_index _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem depth_sum_eq_zero_off_pairs (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : weightedAdjacentPairSum top bot a (r, i) = 0 := by
  simp only [weightedAdjacentPairSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [adjacentPairWeights]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem interlacing_tail_difference_decomposition {x y : Fin n → ℝ≥0} (hI : InterlacingTails x y) (i : Fin n) :
    level2 x i - level2 y i ≤ x i ∧ x i - (level2 x i - level2 y i) = level2 y i - level2 x ((i : ℕ) + 1) ∧
    level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1)) = level2 y i - level2 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨hBound, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := tail_sum_eq_add_tail_sum_succ x i
  have hy := tail_sum_eq_add_tail_sum_succ y i
  have r1 : ((level2 x i - level2 y i : ℝ≥0) : ℝ) = level2 x i - level2 y i := NNReal.coe_sub h1
  have r2 : ((level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) :=
    NNReal.coe_sub hBound
  have hCoeSub : ((level2 y i - level2 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = level2 y i - level2 x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (level2 x i : ℝ) = x i + level2 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (level2 y i : ℝ) = y i + level2 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have hCoeLe : (level2 x ((i : ℕ) + 1) : ℝ) ≤ level2 y i := NNReal.coe_le_coe.mpr h3
  have hCoeLeSucc : (level2 y ((i : ℕ) + 1) : ℝ) ≤ level2 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr hBound
  have l1 : level2 x i - level2 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have hDiffLe : level2 x ((i : ℕ) + 1) - level2 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, hDiffLe, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, hCoeSub]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub hDiffLe, r2, hCoeSub]; linarith

theorem depth_sum_le_of_interlacing (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, InterlacingTails (fun i => a (top β, i)) fun i => a (bot β, i)) : weightedAdjacentPairSum top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [depth_sum_top_eq_tail_gap top bot hinj]
      exact (interlacing_tail_difference_decomposition (hI β) i).1
    · rw [depth_sum_bot_eq_next_tail_gap top bot hinj]
      exact (interlacing_tail_difference_decomposition (hI β) i).2.2.1
  · push Not at h
    rw [depth_sum_eq_zero_off_pairs top bot a r h]
    simp

theorem remainder_eq_on_paired_rows (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, InterlacingTails (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - weightedAdjacentPairSum top bot a) (top β, i) = (a - weightedAdjacentPairSum top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, depth_sum_top_eq_tail_gap top bot hinj, depth_sum_bot_eq_next_tail_gap top bot hinj]
  exact (interlacing_tail_difference_decomposition (hI β) i).2.1.trans (interlacing_tail_difference_decomposition (hI β) i).2.2.2.symm

end RowGramBoundOfDepthReduction

open RowGramBoundOfDepthReduction

theorem row_gram_bound_of_depth_reduction : RowGramBoundOfDepthReduction := by
  intro hForm hPartition hMainApp hDeltaBound hOver hReductionInput hInput hAuxiliary hNLe p _ _ W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound hWAux
  refine hForm p W n ξ κ ζ hFBound (hPartition p W n ξ κ ζ hFBound ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have hExistsC : ∀ x : B × Fin n, ∃ c, SaturatedRowWitness ξ κ Z w top bot N s a
      (rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNonzero : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := hInput hNLe p W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound
      (hReductionInput hNLe hAuxiliary p W n ζ ξ κ hn hp2 hExistsE hPeriodAux hTRpow hFBound hWAux) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p)) (Finset.univ.image fun v => ((N v : ResidueClosureWittVectors p).coeff 0 : PrimeCoordinates.PrimeFieldClosure p)))
      hNonzero hU hF
    exact ⟨_, hOver p W n ξ κ ζ hFBound Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using hExistsC
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SaturatedRowWitness ξ κ Z w top bot N s a
      (∑ x ∈ S, rowTailGap top bot a x.1 x.2 • adjacentPairWeights (top x.1) (bot x.1) x.2 + (a - weightedAdjacentPairSum top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, hDeltaBound p W n ξ κ ζ hFBound Z w top bot k N s a _ hU hF hinj (remainder_eq_on_paired_rows top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, hMainApp p W n ξ κ ζ hFBound Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← weightedAdjacentPairSum, add_tsub_cancel_of_le (depth_sum_le_of_interlacing top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.SaturatedFiltration
