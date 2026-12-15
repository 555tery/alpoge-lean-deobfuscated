/- Reading edition
Bounds logarithmic height using local coordinate estimates and expresses the boundary
count as a sum of logarithmic prime norms over finite places.
-/

module
public import P.Consequences.C.CotangentGeneratorsOnEmptyLocus
public import P.Vojta.P.PairHeightConjectureReduction
import P.Consequences.F.FinitePlaceNumeratorSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalHeightEstimates
open NumberField Height ArithmeticCore.V IsDedekindDomain

private theorem exists_finite_nonunit_places {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι]
    (f : ι → F) : ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNonzero
  exact hw ((Set.Finite.mem_toFinset _).2 (Set.mem_biUnion hi hNonzero))

open Classical in
theorem log_height_le_of_local_estimates {F B κ η : Type} [Field F] [NumberField F] [Finite B] [Finite κ]
    [Finite η] (y : η → F) (i₀ : η) (hy : y i₀ ≠ 0) (j : B → F) (u : B → κ → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (hJInfNe : ∀ v, j (a v) ≠ 0)
    (hJFinNe : ∀ w, j (b w) ≠ 0) (hu0 : ∀ (w : FinitePlace F) t, u (b w) t ≠ 0)
    (infScale : InfinitePlace F → ℝ) (hInfOneLe : ∀ v, 1 ≤ infScale v)
    (hInfBound3 : ∀ (v : InfinitePlace F) i, v (y i) ≤ infScale v * v (j (a v)))
    (PrimeFieldClosure : FinitePlace F → ℝ) (hFinOneLe : ∀ w, 1 ≤ PrimeFieldClosure w) (hFinite52 : (Function.mulSupport PrimeFieldClosure).Finite)
    (hFinBound3 : ∀ (w : FinitePlace F) i, w (y i) ≤ PrimeFieldClosure w * w (j (b w))) :
    logHeight y ≤
      placeLogSum j u a b + ∑ v, (v.mult : ℝ) * Real.log (infScale v) + ∑ᶠ w, Real.log (PrimeFieldClosure w) +
        ∑ᶠ w : FinitePlace F,
          if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  have := Fintype.ofFinite η
  have : Nonempty η := ⟨i₀⟩
  obtain ⟨T1, hT1⟩ := exists_finite_nonunit_places y
  obtain ⟨hMulLe17, hUpperBound⟩ := exists_finite_nonunit_places j
  obtain ⟨hBetaLe5, hTCube⟩ := exists_finite_nonunit_places fun p : B × κ => u p.1 p.2
  set T := T1 ∪ hMulLe17 ∪ hBetaLe5 ∪ hFinite52.toFinset with hT
  have hInvTLe2 : ∀ w ∉ T, w ∉ T1 := fun w hw h => hw (by simp [hT, h])
  have hHundredLeTSq : ∀ w ∉ T, w ∉ hMulLe17 := fun w hw h => hw (by simp [hT, h])
  have hOutsideT : ∀ w ∉ T, w ∉ hBetaLe5 := fun w hw h => hw (by simp [hT, h])
  have hOneEstimate : ∀ w ∉ T, PrimeFieldClosure w = 1 := fun w hw => by
    by_contra h
    exact hw (by simp [hT, h])
  set c : FinitePlace F → ℝ := fun w =>
    if ∃ t, w (u (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hc
  have hCoeffEq9 : ∀ w ∉ T, c w = 0 := fun w hw => by
    simp only [hc]
    rw [if_neg]
    push_neg
    exact fun t => hTCube w (hOutsideT w hw) (b w, t) (hu0 w t)
  have hy0 : y ≠ 0 := fun h0 => hy (congrFun h0 i₀)
  have hInfiniteSupPos : ∀ v : InfinitePlace F, 0 < ⨆ i, v (y i) := fun v =>
    lt_of_lt_of_le ((InfinitePlace.pos_iff (w := v)).2 hy)
      (le_ciSup (f := fun i => v (y i)) (Finite.bddAbove_range _) i₀)
  have hFiniteSupPos : ∀ w : FinitePlace F, 0 < ⨆ i, w (y i) := fun w =>
    lt_of_lt_of_le ((FinitePlace.pos_iff (w := w)).2 hy)
      (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀)
  have hinf : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) ≤
      v.mult * Real.log (v (j (a v))) + v.mult * Real.log (infScale v) := fun v => by
    have hj := (InfinitePlace.pos_iff (w := v)).2 (hJInfNe v)
    have hK : 0 < infScale v := lt_of_lt_of_le zero_lt_one (hInfOneLe v)
    rw [← mul_add, ← Real.log_mul hj.ne' hK.ne']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (hInfiniteSupPos v) ?_) (Nat.cast_nonneg _)
    rw [mul_comm]
    exact ciSup_le (hInfBound3 v)
  have hfin : ∀ w : FinitePlace F,
      Real.log (⨆ i, w (y i)) ≤ (Real.log (w (j (b w))) - c w) + Real.log (PrimeFieldClosure w) + c w :=
    fun w => by
    have hj := (FinitePlace.pos_iff (w := w)).2 (hJFinNe w)
    have hK : 0 < PrimeFieldClosure w := lt_of_lt_of_le zero_lt_one (hFinOneLe w)
    have : Real.log (⨆ i, w (y i)) ≤ Real.log (w (j (b w))) + Real.log (PrimeFieldClosure w) := by
      rw [← Real.log_mul hj.ne' hK.ne']
      refine Real.log_le_log (hFiniteSupPos w) ?_
      rw [mul_comm]
      exact ciSup_le (hFinBound3 w)
    linarith
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw => by
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT1 w (hInvTLe2 w hw) i hi]
    · rw [← hT1 w (hInvTLe2 w hw) i₀ hy]
      exact le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) i₀
  have hValJOne : ∀ w ∉ T, w (j (b w)) = 1 := fun w hw => hUpperBound w (hHundredLeTSq w hw) _ (hJFinNe w)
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
      ∑ w ∈ T, (Real.log (w (j (b w))) - c w) := by
    unfold placeLogSum
    congr 1
    rw [finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hShiftX3
      refine hw ?_
      have := hCoeffEq9 w hShiftX3
      simp only [hc] at this
      simp only [hValJOne w hShiftX3, Real.log_one, this, sub_zero])]
  have hK : ∑ᶠ w, Real.log (PrimeFieldClosure w) = ∑ w ∈ T, Real.log (PrimeFieldClosure w) :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hShiftX3
      exact hw (by simp only [hOneEstimate w hShiftX3, Real.log_one]))
  have hC : ∑ᶠ w, c w = ∑ w ∈ T, c w :=
    finsum_eq_sum_of_support_subset (s := T) _ (fun w hw => by
      by_contra hShiftX3
      exact hw (hCoeffEq9 w hShiftX3))
  have hA := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hinf v
  have hB := Finset.sum_le_sum fun w (_ : w ∈ T) => hfin w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hB
  rw [Finset.sum_add_distrib] at hA
  rw [hH, hS, hK, hC]
  linarith

private theorem finite_place_mk_lt_iff_valuation_lt {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

variable {k : Type} [Field k] {r : ℕ} {Index3 : Type} {ρ : Index3 → MvPolynomial (Fin (r + 1)) k}

open Classical in
theorem boundary_count_eq_sum_finite_places (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) :
    ω.boundaryCount2 z = ∑ᶠ w : FinitePlace F,
      if ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 := by
  let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
      FinitePlace.maximalIdeal_mk⟩
  unfold importedLogForms.boundaryCount2
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
  have hc : (∀ o, ω.Λ o = ∅ → ∃ j, (E w).valuation F (z o) < (E w).valuation F (z j)) ↔
      ∀ o, ω.Λ o = ∅ → ∃ j, w (z o) < w (z j) := by
    refine forall_congr' fun o => imp_congr_right fun _ => exists_congr fun j => ?_
    rw [← finite_place_mk_lt_iff_valuation_lt, hw]
  rw [finsum_eq_if]
  simp only [hc]
  rfl

open Classical in
theorem sum_log_norm_le_boundary_count (ω : importedLogForms ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzOne2 : z o = 1) (ho : ω.Λ o = ∅)
    (P : FinitePlace F → Prop) (hP : ∀ w, P w → ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)) :
    ∑ᶠ w : FinitePlace F, (if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
      ω.boundaryCount2 z := by
  have hLogNormBound : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  have hPowLe : {w : FinitePlace F | ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j)} ⊆
      ⋃ l, {w : FinitePlace F | 1 < w (z l)} := fun w hw => by
    obtain ⟨l, hl⟩ := hw o ho
    rw [hzOne2, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hFiniteUnion : (⋃ l, {w : FinitePlace F | 1 < w (z l)}).Finite := by
    refine Set.finite_iUnion fun l => ?_
    by_cases hl : z l = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (z l) := hw
      rw [hl, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
  have hFiniteSupport4 : (Function.support fun w : FinitePlace F =>
      if ∀ o', ω.Λ o' = ∅ → ∃ j, w (z o') < w (z j) then
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hFiniteUnion.subset fun w hw => hPowLe (by
      by_contra h
      exact hw (if_neg h))
  have hSupportBound5 : (Function.support fun w : FinitePlace F =>
      if P w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite :=
    hFiniteUnion.subset fun w hw => hPowLe (by
      by_contra h
      refine hw (if_neg fun hGeneratedAux => h (hP w hGeneratedAux)))
  rw [boundary_count_eq_sum_finite_places]
  refine finsum_le_finsum hSupportBound5 hFiniteSupport4 fun w => ?_
  by_cases hGeneratedAux : P w
  · rw [if_pos hGeneratedAux, if_pos (hP w hGeneratedAux)]
  · rw [if_neg hGeneratedAux]
    split_ifs
    · exact hLogNormBound w
    · exact le_rfl

end ArithmeticResults.LogCotangent2.LocalHeightEstimates
