/- Reading edition
Expresses normalized tuple heights using finitely many places and establishes the leading
system estimate with an explicit error constant depending on the number of independent
variables.
-/

module
public import P.Vojta.L.LocalFrameMinorBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.CenteredGaussianCombinations.LeadingSystemHeights
open Finset NumberField Height Module

theorem exists_finset_unit_places_outside {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra hNonzero
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi hNonzero

theorem log_height_eq_sum_over_places {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra hPlace8
      exact hw (hout w hPlace8))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end ArithmeticCore.V.CenteredGaussianCombinations.LeadingSystemHeights

namespace ArithmeticCore.V.CenteredGaussianCombinations
open Finset NumberField Height Module System HeightFunctions LeadingSystemHeights LocalFrameBounds

theorem leading_system_bound_holds : leadingSystemBound := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => exists_frame_bound_infinite_place S h hl hN w
  have hfin := fun w : FinitePlace F => exists_frame_bound_finite_place S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hImageEq9 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, hXUnitsOutside⟩ := exists_finset_unit_places_outside x
  obtain ⟨minorPlaces, hMinorUnitsOutside⟩ := exists_finset_unit_places_outside (S.restrictedTuple v)
  obtain ⟨jacobianPlaces, hJacobianUnitsOutside⟩ := exists_finset_unit_places_outside (fun k : S.Frame => S.frameLogJacobian lead x v k)
  set T := T1 ∪ minorPlaces ∪ jacobianPlaces with hT
  have hOutsideXPlaces : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hOutsideMinorPlaces : ∀ w ∉ T, w ∉ minorPlaces := fun w hw h2 => hw (by simp [hT, h2])
  have hOutsideJacobianPlaces : ∀ w ∉ T, w ∉ jacobianPlaces := fun w hw h3 => hw (by simp [hT, h3])
  have hInlMinorOne : S.restrictedTuple v ⟨Sum.inl, rfl⟩ = 1 := by
    have hInlBlock := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [hInlBlock, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.restrictedTuple v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.restrictedTuple v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set infiniteLogJacobian : InfinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (a w))) with hPosVal
  set finiteLogJacobian : FinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (b w))) with hJAux3
  have hH : logHeight (S.restrictedTuple v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_over_places (S.restrictedTuple v) ⟨Sum.inl, rfl⟩ hInlMinorOne T fun w hw i hi => hMinorUnitsOutside w (hOutsideMinorPlaces w hw) i hi
  have hB : ∀ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_over_places (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => hXUnitsOutside w (hOutsideXPlaces w hw) l hl'
  have hF : placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * infiniteLogJacobian w + ∑ w ∈ T, finiteLogJacobian w := by
    rw [placeLogSum]
    congr 1
    refine (finsum_congr (g := finiteLogJacobian) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.frameRatio2 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, hJAux3]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hPlace8
    apply hw
    simp only [hJAux3]
    rw [hJacobianUnitsOutside w (hOutsideJacobianPlaces w hPlace8) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ infiniteLogJacobian w + ∑ s, M s w + c0 := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (a w)) := w.1.pos (ha w).1
    have hSupPos3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hSupPos2 : 0 < ⨆ J, w (S.restrictedTuple v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hInlMinorOne, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hSupPos3 s
    have hle : (⨆ J, w (S.restrictedTuple v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have hLogBound28 := Real.log_le_log hSupPos2 hle
    rw [Real.log_mul hK.ne' (mul_pos hProductSqBound hAbsPos5).ne', Real.log_mul hProductSqBound.ne' hAbsPos5.ne',
      Real.log_prod (fun s _ => (hSupPos3 s).ne'), ← mul_pow, Real.log_pow] at hLogBound28
    simp only [hP, hPosVal, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ finiteLogJacobian w + ∑ s, M' s w := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (b w)) := w.1.pos (hb w).1
    have hSupPos3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hSupPos2 : 0 < ⨆ J, w (S.restrictedTuple v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [hInlMinorOne, map_one]))
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hSupPos3 s
    have hle : (⨆ J, w (S.restrictedTuple v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (b w)) :=
      Real.iSup_le (hImageEq9 w) (by positivity)
    have hLogBound28 := Real.log_le_log hSupPos2 hle
    rw [Real.log_mul hProductSqBound.ne' hAbsPos5.ne', Real.log_prod (fun s _ => (hSupPos3 s).ne')] at hLogBound28
    simp only [hP', hJAux3, hM']
    linarith
  have hSumMultEqFinrank : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * infiniteLogJacobian w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * infiniteLogJacobian w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, hSumMultEqFinrank,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, finiteLogJacobian w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (finiteLogJacobian w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hSumPlaceDecomposition : ∑ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, hSumPlaceDecomposition]
  linarith

end ArithmeticCore.V.CenteredGaussianCombinations
