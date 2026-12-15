/- Reading edition
Bounds the logarithmic height of a vector by a place-wise Jacobian sum plus logarithms of
local bounds. It does this by controlling each coordinate at infinite and finite places
relative to chosen denominators.
-/

module
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
open NumberField Height ArithmeticCore.V

private theorem exists_finset_finite_place_eq_one_outside {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNonzero))

theorem logHeight_le_of_local_place_bounds {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite η]
    (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) (hajNe : ∀ v, j (a v) ≠ 0) (hJ6 : ∀ w, j (b w) ≠ 0)
    (hunit : ∀ (w : FinitePlace F) t, w (u (b w) t) = 1) (hHeightAux4 : InfinitePlace F → ℝ)
    (hFirstFactorGeOne : ∀ v, 1 ≤ hHeightAux4 v) (hKBound11 : ∀ (v : InfinitePlace F) i, v (y i) ≤ hHeightAux4 v * v (j (a v)))
    (PrimeFieldClosure : FinitePlace F → ℝ) (hSecondFactorGeOne : ∀ w, 1 ≤ PrimeFieldClosure w) (hSupportFinite3 : (Function.mulSupport PrimeFieldClosure).Finite)
    (hKBound5 : ∀ (w : FinitePlace F) i, w (y i) ≤ PrimeFieldClosure w * w (j (b w))) :
    logHeight y ≤
      placeLogSum j u a b + ∑ v, (v.mult : ℝ) * Real.log (hHeightAux4 v) + ∑ᶠ w, Real.log (PrimeFieldClosure w) := by
  classical
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, hT1⟩ := exists_finset_finite_place_eq_one_outside y
  obtain ⟨hMulLe17, hUpperBound⟩ := exists_finset_finite_place_eq_one_outside j
  set T := T1 ∪ hMulLe17 ∪ hSupportFinite3.toFinset with hT
  have hInvTLe2 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have hHundredLeTSq : ∀ w ∉ T, w ∉ hMulLe17 := fun w hw h => hw (by simp [hT, h])
  have hOutsideT : ∀ w ∉ T, PrimeFieldClosure w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have hInfiniteSupPos : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have hFiniteSupPos : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (hHeightAux4 v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (hajNe v)
    have hK : 0 < hHeightAux4 v := lt_of_lt_of_le zero_lt_one (hFirstFactorGeOne v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (hInfiniteSupPos v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (hKBound11 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (PrimeFieldClosure w) := fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (hJ6 w)
    have hK : 0 < PrimeFieldClosure w := lt_of_lt_of_le zero_lt_one (hSecondFactorGeOne w)
    rw [← Real.log_mul hj.ne' hK.ne']
    refine Real.log_le_log (hFiniteSupPos w) ?_
    rw [mul_comm]
    exact ciSup_le (hKBound5 w)
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT1 w (hInvTLe2 w hw) i hi]
    · rw [← hT1 w (hInvTLe2 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have hValJOne : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => hUpperBound w (hHundredLeTSq w hw) _ (hJ6 w)
  have hH : logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
    rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
      finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
        by_contra hShiftX3
        exact hw (hout w hShiftX3))]
    have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
      Finset.prod_pos fun v _ => pow_pos (hInfiniteSupPos v) _
    have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => hFiniteSupPos w
    rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (hInfiniteSupPos v) _).ne'),
      Real.log_prod (fun w _ => (hFiniteSupPos w).ne')]
    simp only [Real.log_pow]
  have hS : placeLogSum j u a b = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) +
      ∑ w ∈ T, Real.log (w (j (b w))) := by
    have hz : ∀ w : FinitePlace F, (if ∃ t, w (u (b w) t) ≠ 1 then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) = 0 := fun w => by simp [hunit w]
    simp only [placeLogSum, hz, sub_zero]
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hShiftX3
      exact hw (by simp only [hValJOne w hShiftX3, Real.log_one]))]
  have hK : ∑ᶠ w, Real.log (PrimeFieldClosure w) = ∑ w ∈ T, Real.log (PrimeFieldClosure w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hShiftX3
      exact hw (by simp only [hOutsideT w hShiftX3, Real.log_one]))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib] at hA hB
  rw [hH, hS, hK]
  linarith

end ArithmeticResults.GeneratedCotangent2.LocalHeightEstimates
