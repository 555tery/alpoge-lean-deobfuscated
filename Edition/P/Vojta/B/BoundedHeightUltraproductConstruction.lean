/- Reading edition
Constructs the subring of sequences with height bounded linearly in J along an
ultrafilter, quotients by the eventually-zero ideal to obtain a field, and establishes
ultraproduct existence.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField StatementData Filter

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private def HasBoundedHeight (U : Ultrafilter ℕ) (J : ℕ → ℝ) (a : ∀ i, F i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ht (a i) ≤ C * J i

private def boundedHeightSubring (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
    [∀ i, NumberField (F i)] (hL : DegreeEstimates) (hIndexJ : ∀ᶠ i in U, 1 ≤ J i) : Subring (∀ i, F i) where
  carrier := {a | HasBoundedHeight U J a}
  mul_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with i hConst2 hNondeg4
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.2.1
    simp only [Pi.mul_apply]
    linarith
  one_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).2.1]⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D + 1, ?_⟩
    filter_upwards [hC, hD, hIndexJ] with i hConst2 hNondeg4 hJi
    have := ((hL.1 (F i)).2.2 (a i) (b i)).2.1
    simp only [Pi.add_apply]
    linarith
  zero_mem' := ⟨0, Eventually.of_forall fun i => by simp [(hL.1 (F i)).1]⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hConst2
    simpa [((hL.1 (F i)).2.2 (a i) (a i)).2.2.2.1] using hConst2

private def eventuallyZeroIdeal (hL : DegreeEstimates) (hIndexJ : ∀ᶠ i in U, 1 ≤ J i) : Ideal (boundedHeightSubring U J F hL hIndexJ) where
  carrier := {a | ∀ᶠ i in U, (a : ∀ i, F i) i = 0}
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai hbIntegrable
    simp [hai, hbIntegrable]
  zero_mem' := Eventually.of_forall fun i => by simp
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with i hai
    simp [hai]

private lemma mem_eventuallyZeroIdeal_dichotomy {hL : DegreeEstimates} {hIndexJ : ∀ᶠ i in U, 1 ≤ J i} (a : boundedHeightSubring U J F hL hIndexJ) :
    a ∈ eventuallyZeroIdeal (F := F) hL hIndexJ ↔ ∀ᶠ i in U, (a : ∀ i, F i) i = 0 := Iff.rfl

private lemma isField_boundedHeightQuotient (hL : DegreeEstimates) (hIndexJ : ∀ᶠ i in U, 1 ≤ J i) :
    IsField (boundedHeightSubring U J F hL hIndexJ ⧸ eventuallyZeroIdeal (F := F) hL hIndexJ) where
  exists_pair_ne := by
    refine ⟨0, 1, Ideal.Quotient.zero_ne_one_iff.mpr ((Ideal.ne_top_iff_one _).mpr fun h => ?_)⟩
    obtain ⟨i, hi⟩ := ((mem_eventuallyZeroIdeal_dichotomy _).mp h).exists
    exact one_ne_zero (α := F i) (by simpa using hi)
  mul_comm := mul_comm
  mul_inv_cancel := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ∀ᶠ i in U, (a : ∀ i, F i) i ≠ 0 := by
      refine Ultrafilter.eventually_not.mpr fun h => hx ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_eventuallyZeroIdeal_dichotomy a).mpr h)
    obtain ⟨C, hC⟩ := a.2
    have hb : HasBoundedHeight U J (fun i => ((a : ∀ i, F i) i)⁻¹) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC] with i hConst2
      rw [((hL.1 (F i)).2.2 ((a : ∀ i, F i) i) 0).2.2.2.2]
      exact hConst2
    refine ⟨Ideal.Quotient.mk _ ⟨_, hb⟩, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_eventuallyZeroIdeal_dichotomy]
    filter_upwards [hna] with i hi
    simp [hi]

private def quotientEval (hL : DegreeEstimates) (hIndexJ : ∀ᶠ i in U, 1 ≤ J i) (i : ℕ)
    (x : boundedHeightSubring U J F hL hIndexJ ⧸ eventuallyZeroIdeal (F := F) hL hIndexJ) : F i :=
  ((Ideal.Quotient.mk_surjective x).choose : ∀ i, F i) i

private lemma quotientEval_mk_eventually (hL : DegreeEstimates) (hIndexJ : ∀ᶠ i in U, 1 ≤ J i) (a : boundedHeightSubring U J F hL hIndexJ) :
    ∀ᶠ i in U, quotientEval hL hIndexJ i (Ideal.Quotient.mk _ a) = (a : ∀ i, F i) i := by
  have h := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (eventuallyZeroIdeal (F := F) hL hIndexJ) a)).choose_spec
  rw [Ideal.Quotient.eq, mem_eventuallyZeroIdeal_dichotomy] at h
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp (by simpa [quotientEval] using hi)

theorem exists_bounded_height_ultraproduct : UltraproductExistenceOfHeights := by
  intro hL U J F _ _ hIndexJ
  have h1 : ∀ᶠ i in U, (1 : ℝ) ≤ J i := hIndexJ.eventually_ge_atTop 1
  have hmax : (eventuallyZeroIdeal (U := U) (F := F) hL h1).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (isField_boundedHeightQuotient hL h1)
  letI : Field (boundedHeightSubring U J F hL h1 ⧸ eventuallyZeroIdeal (F := F) hL h1) := Ideal.Quotient.field _
  haveI : CharZero (boundedHeightSubring U J F hL h1 ⧸ eventuallyZeroIdeal (F := F) hL h1) := by
    refine charZero_of_inj_zero fun n hn => ?_
    rw [← map_natCast (Ideal.Quotient.mk (eventuallyZeroIdeal (F := F) hL h1)), Ideal.Quotient.eq_zero_iff_mem, mem_eventuallyZeroIdeal_dichotomy] at hn
    obtain ⟨i, hi⟩ := hn.exists
    exact_mod_cast (by simpa using hi : ((n : F i)) = 0)
  refine ⟨BoundedUltraproduct.mk (boundedHeightSubring U J F hL h1 ⧸ eventuallyZeroIdeal (F := F) hL h1) (quotientEval hL h1) ?_ ?_ ?_ ?_ ?_⟩
  · have := quotientEval_mk_eventually (F := F) hL h1 1
    rw [map_one] at this
    simpa using this
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := quotientEval_mk_eventually (F := F) hL h1 (a + b)
    rw [map_add] at h
    filter_upwards [h, quotientEval_mk_eventually (F := F) hL h1 a, quotientEval_mk_eventually (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := quotientEval_mk_eventually (F := F) hL h1 (a * b)
    rw [map_mul] at h
    filter_upwards [h, quotientEval_mk_eventually (F := F) hL h1 a, quotientEval_mk_eventually (F := F) hL h1 b] with i hi ha hb
    rw [hi, ha, hb]
    rfl
  · intro x
    exact (Ideal.Quotient.mk_surjective x).choose.2
  · intro a C ha
    refine ⟨Ideal.Quotient.mk _ ⟨a, C, ha⟩, ?_⟩
    exact quotientEval_mk_eventually (F := F) hL h1 ⟨a, C, ha⟩

end ArithmeticCore.V.AbcCriteria.Assumptions2
