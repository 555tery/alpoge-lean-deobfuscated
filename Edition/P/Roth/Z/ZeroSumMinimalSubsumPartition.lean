/- Reading edition
Proves that every vanishing finite sum in an abelian group splits into disjoint minimal
vanishing subsums covering all nonzero terms, by induction on the number of nonzero
entries.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem exists_minimal_vanishing_subsum {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (hNonzero : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, IsMinimalVanishingSubsum y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have hSumAux5 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have hSNe : S.Nonempty := by
    obtain ⟨i, hi⟩ := hNonzero
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have hMapNeZero3 : C.Nonempty := ⟨S, by simp [hC, hSNe, hSumAux5]⟩
  obtain ⟨I, hComponentAux, hIMinimal⟩ := C.exists_min_image Finset.card hMapNeZero3
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at hComponentAux
  obtain ⟨hIS, hNeTop3, hISum⟩ := hComponentAux
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, hISum, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := hNeTop3.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using hISum)
  · intro J hJI hJNe hSumAux16
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, hJNe, hSumAux16⟩
    have h1 := hIMinimal J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem minimal_vanishing_subsum_congr {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : IsMinimalVanishingSubsum y I) :
    IsMinimalVanishingSubsum z I := by
  obtain ⟨hcard, hnz, hsum, hMin2⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J hIndexJ hJNe => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (hIndexJ.subset hi)]
    exact hMin2 J hIndexJ hJNe

private theorem exists_minimal_subsum_partition_aux {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, IsMinimalVanishingSubsum y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases hNonzero : ∃ i, y i ≠ 0
  swap
  · push Not at hNonzero
    exact ⟨∅, by simp, by simp, fun i hi => absurd (hNonzero i) hi⟩
  obtain ⟨I, hI⟩ := exists_minimal_vanishing_subsum y hsum hNonzero
  have hICard := hI.1
  have hICond := hI.2.1
  have hISum := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, hISum, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [hICond j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', hPartition8, hPartitionAux5, hPartitionSpec⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J hIndexJ j hj hIntegralQ
    exact (hPartition8 J hIndexJ).2.1 j hj (by simp [hy', hIntegralQ])
  have hAgree : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J hIndexJ j hj
    simp [hy', hout J hIndexJ j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J hIndexJ
    rcases Finset.mem_insert.mp hIndexJ with hIndexJ | hIndexJ
    · rw [hIndexJ]
      exact hI
    · exact minimal_vanishing_subsum_congr (hAgree J hIndexJ) (hPartition8 J hIndexJ)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j hIntegralQ hjB => hout B hB j hjB hIntegralQ
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j hValMem2 hIntegralQ => hout A hA j hValMem2 hIntegralQ
    · exact hPartitionAux5 A hA B hB hAB
  · intro i hi
    by_cases hiNotRange : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', hiNotRange⟩
    · obtain ⟨J, hIndexJ, hiNotMem⟩ := hPartitionSpec i (by simp [hy', hiNotRange, hi])
      exact ⟨J, Finset.mem_insert_of_mem hIndexJ, hiNotMem⟩

theorem zero_sum_minimal_partition : MinimalZeroSumDecomposition := by
  unfold MinimalZeroSumDecomposition
  intro R _ ι _ _ y hsum
  classical
  exact exists_minimal_subsum_partition_aux _ y rfl hsum

end ArithmeticCore.Roth2.Subspace2
