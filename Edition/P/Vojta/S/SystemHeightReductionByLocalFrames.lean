/- Reading edition
Selects frames at infinite and finite places to bound a system height, then absorbs the
logarithmic error into the forward growth bound.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatementsPart2
public import P.Vojta.L.LeadingSystemHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open Finset NumberField Height Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs ArithmeticCore.V.CenteredGaussianCombinations HeightFunctions System
  LeadingSystemHeights LocalFrameBounds

private theorem exists_frames_with_height_bound (S : System) (lead : S.B → S.σ) (hl : S.IsCompatibleLead lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.satisfiesStageHypotheses x v) (hN : S.isNormalized lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0) ∧ (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0) ∧
      logHeight (S.restrictedTuple v) ≤ placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b +
        ∑ s, blockLogHeight S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => exists_frame_bound_infinite_place S h hl hN w
  choose b hb hbu hImageEq9 using fun w : FinitePlace F => exists_frame_bound_finite_place S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, hXUnitsOutside⟩ := exists_finset_unit_places_outside x
  obtain ⟨minorPlaces, hMinorUnitsOutside⟩ := exists_finset_unit_places_outside (S.restrictedTuple v)
  obtain ⟨jacobianPlaces, hJacobianUnitsOutside⟩ := exists_finset_unit_places_outside (fun k : S.Frame => S.frameLogJacobian lead x v k)
  set T := T1 ∪ minorPlaces ∪ jacobianPlaces with hT
  have hOutsideXPlaces : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hOutsideMinorPlaces : ∀ w ∉ T, w ∉ minorPlaces := fun w hw h2 => hw (by simp [hT, h2])
  have hOutsideJacobianPlaces : ∀ w ∉ T, w ∉ jacobianPlaces := fun w hw h3 => hw (by simp [hT, h3])
  have auxiliaryBlockCompatibility : S.restrictedTuple v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.restrictedTuple v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.restrictedTuple v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set infiniteLogJacobian : InfinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (a w))) with hPosVal
  set finiteLogJacobian : FinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (b w))) with hJAux3
  have hH : logHeight (S.restrictedTuple v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_over_places (S.restrictedTuple v) ⟨Sum.inl, rfl⟩ auxiliaryBlockCompatibility T fun w hw i hi => hMinorUnitsOutside w (hOutsideMinorPlaces w hw) i hi
  have hB : ∀ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_over_places (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => hXUnitsOutside w (hOutsideXPlaces w hw) l hl'
  have hF : placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * infiniteLogJacobian w + ∑ w ∈ T, finiteLogJacobian w := by
    rw [placeLogSum]
    congr 1
    refine (finsum_congr (g := finiteLogJacobian) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.frameRatio2 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, hJAux3]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hPlace8
    apply hw
    dsimp only
    rw [hJacobianUnitsOutside w (hOutsideJacobianPlaces w hPlace8) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ infiniteLogJacobian w + ∑ s, M s w + c0 := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (a w)) := w.1.pos (ha w).1
    have hFiberSupPos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hSupPos4 : 0 < ⨆ J, w (S.restrictedTuple v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hFiberSupPos s
    have hle : (⨆ J, w (S.restrictedTuple v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have hLogBound28 := Real.log_le_log hSupPos4 hle
    rw [Real.log_mul hK.ne' (mul_pos hProductSqBound hAbsPos5).ne', Real.log_mul hProductSqBound.ne' hAbsPos5.ne',
      Real.log_prod (fun s _ => (hFiberSupPos s).ne'), ← mul_pow, Real.log_pow] at hLogBound28
    simp only [hP, hPosVal, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ finiteLogJacobian w + ∑ s, M' s w := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (b w)) := w.1.pos (hb w).1
    have hFiberSupPos : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have hSupPos4 : 0 < ⨆ J, w (S.restrictedTuple v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => hFiberSupPos s
    have hle : (⨆ J, w (S.restrictedTuple v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (b w)) :=
      Real.iSup_le (hImageEq9 w) (by positivity)
    have hLogBound28 := Real.log_le_log hSupPos4 hle
    rw [Real.log_mul hProductSqBound.ne' hAbsPos5.ne', Real.log_prod (fun s _ => (hFiberSupPos s).ne')] at hLogBound28
    simp only [hP', hJAux3, hM']
    linarith
  have hSumMultEqFinrank : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * infiniteLogJacobian w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * infiniteLogJacobian w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          hSumMultEqFinrank, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, finiteLogJacobian w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (finiteLogJacobian w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hSumPlaceDecomposition : ∑ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, hSumPlaceDecomposition]
  linarith

private theorem frame_log_error_le_forward_growth {a : ℕ} {G G' : ℕ → ℕ} (hS : ForwardStep a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have auxiliaryBlockCompatibility : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have hIterNine : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 8 (G m)).trans (hIterNine ▸ hS.2 m)
  have hMulLe : n * ((n + 1) * 3) ≤ baseGrowth a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hPowLe : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans hPowLe))
  have hLogBound28 : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left hLogBound28 (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (hMulLe.trans (hS.1.2 m)).trans hG

theorem system_reduction_after_forward_step : holdsAfterForwardStep SystemReduction := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := exists_frames_with_height_bound S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact frame_log_error_le_forward_growth hS S.σ S.ν

end ArithmeticCore.V.FourPointHypotheses
