/- Reading edition
Splits finite point configurations so every crossing distance controls the diameter with
factor equal to the ambient cardinality, or one for nonarchimedean absolute values.
-/

module
public import P.Arithmetic.F.FilteredChartTreeStatements

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Difference

variable {ι L : Type} [Field L] (v : AbsoluteValue L ℝ) {a : ι → L}

private theorem exists_positive_diameter_pair (ha : Function.Injective a) {T : Finset ι} (hT : 2 ≤ T.card) :
    ∃ i₀ ∈ T, ∃ j₀ ∈ T, ∃ D, 0 < D ∧ v (a j₀ - a i₀) = D ∧
      ∀ m ∈ T, ∀ m' ∈ T, v (a m - a m') ≤ D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hT
  obtain ⟨⟨i₀, j₀⟩, hp, hmax⟩ := (T ×ˢ T).exists_max_image (fun p => v (a p.2 - a p.1))
    ⟨(x, y), Finset.mk_mem_product hx hy⟩
  rw [Finset.mem_product] at hp
  refine ⟨i₀, hp.1, j₀, hp.2, _, ?_, rfl,
    fun m hm m' hm' => hmax (m', m) (Finset.mk_mem_product hm' hm)⟩
  exact (v.pos (sub_ne_zero.2 (ha.ne hxy.symm))).trans_le
    (hmax (x, y) (Finset.mk_mem_product hx hy))

variable [DecidableEq ι]

private theorem separated_splits_nonarchimedean (ha : Function.Injective a) (hWitness : IsNonarchimedean v) :
    HasSeparatedSplits v a 1 := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, hjMem14, D, hD, hDiffEq3, hmax⟩ := exists_positive_diameter_pair v ha hT
  refine ⟨T.filter (fun l => v (a l - a i₀) < D), Finset.filter_subset _ _,
    ⟨i₀, by simp [hi₀, hD]⟩, ⟨j₀, by simp [hjMem14, hDiffEq3]⟩, ?_⟩
  intro l hl l' hl' m hm m' hm'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_lt] at hl hl'
  rw [one_mul, v.map_sub (a l)]
  refine (hmax m hm m' hm').trans (not_lt.1 fun hlt => ?_)
  have h := hWitness (a l' - a l) (a l - a i₀)
  rw [sub_add_sub_cancel] at h
  exact ((hl'.2 hl'.1).trans h).not_gt (sup_lt_iff.2 ⟨hlt, hl.2⟩)

private theorem separated_splits_card [Fintype ι] (ha : Function.Injective a) :
    HasSeparatedSplits v a (Fintype.card ι) := by
  intro T hT
  obtain ⟨i₀, hi₀, j₀, hjMem14, D, hD, hDiffEq3, hmax⟩ := exists_positive_diameter_pair v ha hT
  have hn : (0 : ℝ) < T.card := by exact_mod_cast (by omega : 0 < T.card)
  have hlt : ∀ k : ℕ, k < T.card → (k : ℝ) * D / T.card < D := fun k hk => by
    rw [div_lt_iff₀ hn, mul_comm D]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) hD
  have hGap8 : ∃ m < T.card - 1, ∀ l ∈ T, v (a l - a i₀) ≤ m * D / T.card ∨
      (m + 1) * D / T.card < v (a l - a i₀) := by
    by_contra! h
    have : Nonempty ι := ⟨i₀⟩
    choose! g hgMem16 hSecondBound8 hFirstBound7 using h
    have hmaps : Set.MapsTo g (Finset.range (T.card - 1)) ((T.erase i₀).erase j₀) := by
      intro k hk
      rw [Finset.coe_range, Set.mem_Iio] at hk
      refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_erase.2 ⟨fun he => ?_, hgMem16 k hk⟩⟩
      · have := hFirstBound7 k hk
        rw [he, hDiffEq3] at this
        exact this.not_gt (by exact_mod_cast hlt (k + 1) (by omega))
      · have := hSecondBound8 k hk
        rw [he, sub_self, map_zero] at this
        exact this.not_ge (div_nonneg (mul_nonneg k.cast_nonneg hD.le) hn.le)
    have hIndexNe3 : j₀ ≠ i₀ := fun he =>
      hD.ne' (by rw [← hDiffEq3, he, sub_self, map_zero])
    have hcard : ((T.erase i₀).erase j₀).card < (Finset.range (T.card - 1)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hIndexNe3, hjMem14⟩),
        Finset.card_erase_of_mem hi₀, Finset.card_range]
      omega
    obtain ⟨x, hx, y, hy, hxy, hMapEq27⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    rw [Finset.mem_range] at hx hy
    have pairwise_first_rows_independent : ∀ x y, x < y → y < T.card - 1 → g x ≠ g y := fun x y hxy hy he => by
      have h1 := hFirstBound7 x (by omega)
      have h2 := hSecondBound8 y hy
      rw [← he] at h2
      have h3 : ((x : ℝ) + 1) * D / T.card ≤ y * D / T.card :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt hxy) hD.le) hn.le
      linarith
    rcases hxy.lt_or_gt with h | h
    · exact pairwise_first_rows_independent x y h hy hMapEq27
    · exact pairwise_first_rows_independent y x h hx hMapEq27.symm
  obtain ⟨m, hm, hGap8⟩ := hGap8
  refine ⟨T.filter (fun l => v (a l - a i₀) ≤ m * D / T.card), Finset.filter_subset _ _,
    ⟨i₀, by simpa [hi₀] using div_nonneg (mul_nonneg m.cast_nonneg hD.le) hn.le⟩,
    ⟨j₀, by simpa [hjMem14, hDiffEq3] using hlt m (by omega)⟩, ?_⟩
  intro l hl l' hl' k hk k' hk'
  simp only [Finset.mem_filter, Finset.mem_sdiff, not_and, not_le] at hl hl'
  have hIdentity := (hGap8 l' hl'.1).resolve_left (not_le.2 (hl'.2 hl'.1))
  have hTriangle := v.sub_le (a l') (a l) (a i₀)
  have hsplit : ((m : ℝ) + 1) * D / T.card = m * D / T.card + D / T.card := by ring
  have hApproxDist : D < v (a l - a l') * T.card := by
    rw [← div_lt_iff₀ hn, v.map_sub]
    linarith [hl.2]
  have hCardIota : (T.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast T.card_le_univ
  nlinarith [hmax k hk k' hk', v.nonneg (a l - a l')]

theorem separated_splits_card_and_one : separatedSplitBounds := by
  intro ι _ _ L _ v a ha
  exact ⟨separated_splits_card v ha, separated_splits_nonarchimedean v ha⟩

end ArithmeticCore.FrobeniusProjectiveFiltration.Difference
