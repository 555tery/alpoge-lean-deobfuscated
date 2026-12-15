/- Reading edition
Constructs a chart tree rooted at any prescribed point from separated splits and a bound
on the absolute value of sums.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

variable {ι L : Type} [Field L] {v : AbsoluteValue L ℝ} {a : ι → L}

private theorem mem_bounded_ratios_of_le_mul (ha : Function.Injective a) {κ : ℝ} {i j k l : ι}
    (hCeil : k ≠ l) (h : v (a i - a j) ≤ κ * v (a k - a l)) : (i, j, k, l) ∈ boundedRatios v a κ := by
  have hpos : 0 < v (a k - a l) := v.pos (sub_ne_zero.2 (ha.ne hCeil))
  refine ⟨hCeil, ?_⟩
  rw [differenceRatio, map_div₀, div_le_iff₀ hpos]
  exact h

private theorem chart_tree_of_external_separation [DecidableEq ι] (ha : Function.Injective a) {scaleLow κ : ℝ} (hκ : scaleLow ≤ κ)
    (homogeneous_eq_span_variable_pow : HasSeparatedSplits v a scaleLow) (hTriangle : ∀ x y : L, v y ≤ scaleLow * v x → v (x + y) ≤ κ * v x)
    (T : Finset ι) :
    (∀ l₁ ∈ T, ∀ l₂ ∈ T, ∀ l₃ ∈ T, ∀ l ∉ T, v (a l₁ - a l₂) ≤ scaleLow * v (a l - a l₃)) →
      ∀ i ∈ T, ShiftChainCondition (boundedRatios v a κ) T i := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT i hi
  rcases lt_or_ge T.card 2 with hc | hc
  · obtain rfl : T = {i} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, fun x hx => Finset.card_le_one.1 (by omega) x hx i hi⟩
    exact ShiftChainCondition.leaf i
  obtain ⟨A, hLeT, hA, hT4, hsplit⟩ := homogeneous_eq_span_variable_pow T hc
  obtain ⟨A', hLogOf, hIA, ⟨j, hIndexOutside⟩, hIdem⟩ : ∃ A' ⊆ T, i ∉ A' ∧ A'.Nonempty ∧
      ∀ l ∈ A', ∀ l' ∈ T \ A', ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ scaleLow * v (a l - a l') := by
    by_cases hiAux : i ∈ A
    · refine ⟨T \ A, Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 h).2 hiAux, hT4, ?_⟩
      rw [Finset.sdiff_sdiff_eq_self hLeT]
      intro l hl l' hl' m hm m' hm'
      rw [v.map_sub (a l)]
      exact hsplit l' hl' l hl m hm m' hm'
    · exact ⟨A, hLeT, hiAux, hA, hsplit⟩
  have hjT := hLogOf hIndexOutside
  have hIMem4 : i ∈ T \ A' := Finset.mem_sdiff.2 ⟨hi, hIA⟩
  have mem {x y z w : ι} (hzw : z ≠ w) (h : v (a x - a y) ≤ scaleLow * v (a z - a w)) :
      (x, y, z, w) ∈ boundedRatios v a κ :=
    mem_bounded_ratios_of_le_mul ha hzw (h.trans (mul_le_mul_of_nonneg_right hκ (v.nonneg _)))
  refine ShiftChainCondition.node hLogOf hIA hIndexOutside
    ⟨fun h => hIA (h ▸ hIndexOutside), hi, hjT, fun l hl => ?_, fun l hl => ?_⟩
    (fun l hl => ⟨fun l' hl' => ?_, fun l' hl' => ?_⟩)
    (ih _ (Finset.sdiff_ssubset hLogOf ⟨j, hIndexOutside⟩) ?_ i hIMem4)
    (ih _ ((Finset.ssubset_iff_of_subset hLogOf).2 ⟨i, hi, hIA⟩) ?_ j hIndexOutside)
  · exact mem (fun h => hIA (h ▸ hIndexOutside)) (hIdem j hIndexOutside i hIMem4 l hl i hi)
  · exact mem (fun h => hl (h ▸ hi)) (hT j hjT i hi i hi l hl)
  · exact mem (fun h => (Finset.mem_sdiff.1 hl').2 (h ▸ hl)) (hIdem l hl l' hl' j hjT i hi)
  · have hLogT := hLogOf hl
    refine mem_bounded_ratios_of_le_mul ha (fun h => hl' (h ▸ hLogT)) ?_
    have h := hTriangle (a l' - a l) (a l - a i) (hT l hLogT i hi l hLogT l' hl')
    rwa [sub_add_sub_cancel] at h
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases hLogT : l ∈ T
    · have hLMem5 : l ∈ A' := by
        by_contra h
        exact hl (Finset.mem_sdiff.2 ⟨hLogT, h⟩)
      exact hIdem l hLMem5 l₃ h₃ l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1
    · exact hT l₁ (Finset.mem_sdiff.1 h₁).1 l₂ (Finset.mem_sdiff.1 h₂).1 l₃
        (Finset.mem_sdiff.1 h₃).1 l hLogT
  · intro l₁ h₁ l₂ h₂ l₃ h₃ l hl
    by_cases hLogT : l ∈ T
    · rw [v.map_sub (a l)]
      exact hIdem l₃ h₃ l (Finset.mem_sdiff.2 ⟨hLogT, hl⟩) l₁ (hLogOf h₁) l₂ (hLogOf h₂)
    · exact hT l₁ (hLogOf h₁) l₂ (hLogOf h₂) l₃ (hLogOf h₃) l hLogT

theorem chart_tree_of_split_and_sum_bounds : chartTreeFromSeparatedSplits := by
  intro ι _ _ L _ v a scaleLow κ ha hκ homogeneous_eq_span_variable_pow hTriangle i
  exact chart_tree_of_external_separation ha hκ homogeneous_eq_span_variable_pow hTriangle Finset.univ
    (fun _ _ _ _ _ _ l hl => absurd (Finset.mem_univ l) hl) i (Finset.mem_univ i)

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
