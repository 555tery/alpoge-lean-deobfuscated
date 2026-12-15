/- Reading edition
Combines infinite and finite place frame estimates to obtain a global frame selection
height bound with an explicit logarithmic constant.
-/

import P.Arithmetic.P.ParametrizationFrameBoundReductions

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily.parametrizationPoles
open Finset NumberField Height Module HeightFunctions V V.CenteredGaussianCombinations V.CenteredGaussianCombinations.LeadingSystemHeights

theorem frame_height_bound_of_place_bounds : FrameHeightBoundFromPlaceBounds := by
  intro infinite_place_bound hFinite24 S Λ lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v hΛ h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => infinite_place_bound S Λ lead hl F x v h hN hΛ w
  have hfin := fun w : FinitePlace F => hFinite24 S Λ lead hl F x v h hN hΛ w
  choose a ha hab using hinf
  choose b hb hbu hImageEq9 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  set m : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} → F :=
    fun p => weightedMinor Λ x v p.1.1 p.1.2 with hm
  have hDecomp3 : weightedMinorHeight2 S Λ x v = logHeight m := rfl
  obtain ⟨T1, hT1⟩ := exists_finset_unit_places_outside x
  obtain ⟨hMulLe17, hUpperBound⟩ := exists_finset_unit_places_outside m
  obtain ⟨jacobianPlaces, hJacobianUnitsOutside⟩ := exists_finset_unit_places_outside (fun k : S.Frame => S.frameLogJacobian lead x v k)
  set T := T1 ∪ hMulLe17 ∪ jacobianPlaces with hT
  have hOutsideXPlaces : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have hOutsideMinorPlaces : ∀ w ∉ T, w ∉ hMulLe17 := fun w hw h2 => hw (by simp [hT, h2])
  have hOutsideJacobianPlaces : ∀ w ∉ T, w ∉ jacobianPlaces := fun w hw h3 => hw (by simp [hT, h3])
  have auxiliaryBlockCompatibility : m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ = 1 := by
    have hWitness := h.2.2.1
    have hDetAux4 : (Matrix.of fun s t => v s (Sum.inl t)).det = 1 := by
      convert Matrix.det_one (n := S.σ) (R := F)
      ext s t
      simp [hWitness, Matrix.one_apply]
    show weightedMinor Λ x v Sum.inl Sum.inl = 1
    rw [weightedMinor, hDetAux4, one_mul]
    refine Finset.prod_eq_one fun t _ => ?_
    split_ifs with ht
    · exact div_self (hΛ _ ht)
    · rfl
  have hnone : ∀ w ∉ T, ¬ ∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l') := by
    rintro w hw ⟨l, hlMem, l', -, hlt⟩
    rw [hT1 w (hOutsideXPlaces w hw) l (hΛ l hlMem)] at hlt
    by_cases h0 : x l' = 0
    · rw [h0, map_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le_one)
    · rw [hT1 w (hOutsideXPlaces w hw) l' h0] at hlt
      exact lt_irrefl _ hlt
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (m J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set infiniteLogJacobian : InfinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (a w))) with hPosVal
  set finiteLogJacobian : FinitePlace F → ℝ := fun w => Real.log (w (S.frameLogJacobian lead x v (b w))) with hJAux3
  set ind : FinitePlace F → ℝ := fun w => @ite _ (∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1) (Classical.propDecidable _)
    (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hind
  set left_independent_input_proof : FinitePlace F → ℝ := fun w => @ite _ (∃ l ∈ Λ, ∃ l', S.β l' = S.β l ∧ w (x l) < w (x l'))
    (Classical.propDecidable _) (Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) 0 with hCount2
  have hH : logHeight m = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    log_height_eq_sum_over_places m ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ auxiliaryBlockCompatibility T fun w hw i hi => hUpperBound w (hOutsideMinorPlaces w hw) i hi
  have hB : ∀ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    log_height_eq_sum_over_places (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => hT1 w (hOutsideXPlaces w hw) l hl'
  have hF : placeLogSum (S.frameLogJacobian lead x v) (S.frameRatio2 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * infiniteLogJacobian w + ∑ w ∈ T, (finiteLogJacobian w - ind w) := by
    rw [placeLogSum]
    congr 1
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hPlace8
    apply hw
    have hu : ¬ ∃ t, w (S.frameRatio2 lead x (b w) t) ≠ 1 := fun hu => hnone w hPlace8 (hbu w hu)
    simp only [hu, ↓reduceIte, sub_zero]
    rw [hJacobianUnitsOutside w (hOutsideJacobianPlaces w hPlace8) (b w) (hb w).1, Real.log_one]
  have hC : blockRadical S.β Λ x = ∑ w ∈ T, left_independent_input_proof w := by
    rw [blockRadical]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra hPlace8
    apply hw
    simp only [hnone w hPlace8, ↓reduceIte]
  have hvb : ∀ w : InfinitePlace F, P w ≤ infiniteLogJacobian w + ∑ s, M s w + c0 := by
    intro w
    have hAbsPos5 : 0 < w (S.frameLogJacobian lead x v (a w)) := w.1.pos (ha w).1
    have hSupPos3 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have hSupPos2 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hSupPos3 s
    have hle : (⨆ J, w (m J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (a w))) :=
      Real.iSup_le (fun J => hab w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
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
    have hSupPos2 : 0 < ⨆ J, w (m J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨(Sum.inl, Sum.inl), rfl, rfl⟩ (by rw [auxiliaryBlockCompatibility, map_one]))
    have hProductSqBound : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => hSupPos3 s
    have hle : (⨆ J, w (m J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.frameLogJacobian lead x v (b w)) :=
      Real.iSup_le (fun J => hImageEq9 w J.1.1 J.1.2 J.2.1 J.2.2) (by positivity)
    have hLogBound28 := Real.log_le_log hSupPos2 hle
    rw [Real.log_mul hProductSqBound.ne' hAbsPos5.ne', Real.log_prod (fun s _ => (hSupPos3 s).ne')] at hLogBound28
    simp only [hP', hJAux3, hM']
    linarith
  have hic : ∀ w, ind w ≤ left_independent_input_proof w := by
    intro w
    simp only [hind, hCount2]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hbu w h1) h2
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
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
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (finiteLogJacobian w - ind w) + ∑ s, ∑ w ∈ T, M' s w + ∑ w ∈ T, left_independent_input_proof w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, ((finiteLogJacobian w - ind w) + ∑ s, M' s w + left_independent_input_proof w) :=
        Finset.sum_le_sum fun w _ => by linarith [hwb w, hic w]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  have hSumPlaceDecomposition : ∑ s, blockLogHeight S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hDecomp3, hH, hF, hSumPlaceDecomposition, hC]
  linarith

end ArithmeticCore.WeightedCopyFamily.parametrizationPoles
