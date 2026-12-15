/- Reading edition
Selects frames with nonzero logarithmic Jacobians at every place and bounds the height of
restricted tangent minors using place sums, block heights and a growth estimate.
-/

module
public import P.Vojta.E.ExplicitHeightBoundImplications
public import P.Vojta.L.LeadingSystemHeightEstimate

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
open Finset NumberField Height Module ArithmeticCore.V.CenteredGaussianCombinations System HeightFunctions LeadingSystemHeights LocalFrameBounds
open Fintype (card)

private theorem exists_frames_with_log_height_bound (S : System) (lead : S.B → S.σ) (hl : S.IsCompatibleLead lead) (F : Type) [Field F]
    [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.satisfiesStageHypotheses x v) (hN : S.isNormalized lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frameLogJacobian lead x v (a w) ≠ 0) ∧ (∀ w, S.frameLogJacobian lead x v (b w) ≠ 0) ∧
      logHeight (S.restrictedTuple v) ≤ placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b +
        ∑ s, blockLogHeight S.β x (S.β (.inl s)) +
          Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => exists_frame_bound_infinite_place S h hl hN w
  have hfin := fun w : FinitePlace F => exists_frame_bound_finite_place S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu hImageEq9 using hfin
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, hXUnitsOutside⟩ := exists_finset_unit_places_outside x
  obtain ⟨minorPlaces, hMinorUnitsOutside⟩ := exists_finset_unit_places_outside (S.restrictedTuple v)
  obtain ⟨jacobianPlaces, hJacobianUnitsOutside⟩ := exists_finset_unit_places_outside (fun k : S.Frame => S.frameLogJacobian lead x v k)
  set T := T1 ∪ minorPlaces ∪ jacobianPlaces with hT
  have hOutsideXPlaces : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hOutsideMinorPlaces : ∀ w ∉ T, w ∉ minorPlaces := fun w hw h2 => hw (by simp [hT, h2])
  have hOutsideJacobianPlaces : ∀ w ∉ T, w ∉ jacobianPlaces := fun w hw h3 => hw (by simp [hT, h3])
  have auxiliaryBlockCompatibility : S.restrictedTuple v ⟨Sum.inl, rfl⟩ = 1 := by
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
    log_height_eq_sum_over_places (S.restrictedTuple v) ⟨Sum.inl, rfl⟩ auxiliaryBlockCompatibility T fun w hw i hi => hMinorUnitsOutside w (hOutsideMinorPlaces w hw) i hi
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
      simp only [hn, ↓reduceIte, sub_zero, hJAux3]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hPlace8
    apply hw
    show Real.log (w (S.frameLogJacobian lead x v (b w))) = 0
    rw [hJacobianUnitsOutside w (hOutsideJacobianPlaces w hPlace8) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ infiniteLogJacobian w + ∑ s, M s w + c0 := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (a w)) := w.1.pos (ha w).1
    have hSupPos3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hSupPos2 : 0 < ⨆ J, w (S.restrictedTuple v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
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
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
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

private theorem frame_factor_le_self_pow {k n : ℕ} (hk : k ≤ n) : k * ((k + 1) * 3) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.le_zero.mp hk]
  have h3 : n + 2 ≤ (n + 2) ^ n := Nat.le_self_pow hn.ne' _
  have hp : (n + 2) ^ (n + 2) = (n + 2) ^ n * (n + 2) ^ 2 := pow_add _ _ _
  have hProductMono : k * ((k + 1) * 3) ≤ n * ((n + 1) * 3) := Nat.mul_le_mul hk (Nat.mul_le_mul_right _ (by omega))
  rw [hp]
  nlinarith

private theorem mul_log_triple_succ_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (k n : ℕ) (hk : k ≤ n) :
    (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ G' n := by
  have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hG.1.2 b))
  have hGLeIterate : G n ≤ G^[99] n := by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 98 (G n)
  have hProductLeGPrime : k * ((k + 1) * 3) ≤ G' n := ((frame_factor_le_self_pow hk).trans (hG.1.2 n)).trans (hGLeIterate.trans (hG.2 n))
  have hLogBound28 : Real.log (((k : ℝ) + 1) * 3) ≤ ((k : ℝ) + 1) * 3 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  calc (k : ℝ) * Real.log (((k : ℝ) + 1) * 3) ≤ (k : ℝ) * (((k : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left hLogBound28 (Nat.cast_nonneg _)
    _ ≤ G' n := by exact_mod_cast hProductLeGPrime

theorem frame_height_bound_of_lift : FrameHeightBoundOfLift := by
  intro G G' hG S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := exists_frames_with_log_height_bound S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  have hc := mul_log_triple_succ_le_lift hG (card S.σ) (card (S.σ ⊕ S.ν)) (by rw [Fintype.card_sum]; omega)
  gcongr

end ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs
