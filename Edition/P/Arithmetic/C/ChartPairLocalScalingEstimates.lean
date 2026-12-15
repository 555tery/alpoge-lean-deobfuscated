/- Reading edition
Bounds selected chart pair entries at finite and infinite places and computes the negative
local logarithmic sum from the scaling parameters.
-/

module
public import P.Arithmetic.B.BranchDifferenceScalingConditions
public import P.Arithmetic.L.LocalLogEvaluationAndUniformThresholds
public import P.Arithmetic.N.NumberFieldHeightsAndLocalBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {ψ φ : Type}

namespace ChartFrameData.CompatibleScaledChartData

variable {C : ChartFrameData la X e} {c : ChartPairSelection s ψ φ} {f : WeightedBasisIndex s.σ.g → X.K} {lam : WeightedBasisIndex s.σ.g → ℝ}
  {B Q : ℝ} {hT : ChartTreeHypotheses} (F : C.BranchScalingData c lam B) {t : ChartPairTables s ψ φ X.F} (h : C.CompatibleScaledChartData c f F.U F.q t)
  (hc : ∀ i, c.lines i = selectedBranchLines (c.vertices i))
  (hf : ∀ k : PluricanonicalIndex s.σ.g, IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1)
    ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem part_and_quotient_abv_le_one {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : ScaledDifferenceBounds w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.complement2 g i j) ≤ 1 := by
  rw [h.ratioEq, h.multiplicity_slice_apply, hu]
  by_cases hij : i = j
  · subst hij
    simp [rescaleByPowers]
  · exact hs i j hij

include hc hf in
theorem finite_place_selective_stack_le_one (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.selectiveStack c (F.finiteLabel l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, hNondeg⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl hNondeg
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.badLocus l hl
  rw [hg]
  have hUpper : t.small c g = (F.U : X.F) := by simp [ChartPairTables.small, hε, h.U_eq]
  have hpc := fun i j => part_and_quotient_abv_le_one F h (w := (FinitePlace.mk l).1) hUpper hsplit i j
  intro z hz
  simp only [ChartPairTables.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨ij, rfl⟩) | ⟨ij, rfl⟩)
  · rw [hUpper, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [ScaledChartTables.selectiveStack, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have hEta13 : η ∈ selectedBranchLines (C.finitePlaceQuadruples l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).finite_place_le_one (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.extendedFrameValues f η (.inl i) ∈ (C.eventual_base_mem η).localIntegralClosure l := by
          have hb := FrameSystem.mem_unit_sublattice_iff.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [ChartFrameData.selectedLineFrames, hl, ↓reduceIte]; exact hEta13)
        simp only [ChartPairSelection.scale_transfer_props, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [ChartPairSelection.scale_transfer_props, zero_smul]
        exact zero_mem _
      · simp only [ChartPairSelection.scale_transfer_props, one_smul, ChartFrameData.extendedFrameValues]
        exact C.line_multiplier_mem_at_finite_place hEta13
  · have hq'' : q' ∈ C.finitePlaceQuadruples l := hq ▸ hq'
    rw [h.isProjective.branch_ratio_eq_of_ne hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem infinite_place_selective_stack_le (v : InfinitePlace X.F) :
    ∀ z ∈ t.selectiveStack c (.inr (F.infiniteLabel v)), v z ≤ s.frameScalingBound := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.infiniteLabel v
  have hUpper : t.small c g = (F.U : X.F)⁻¹ := by simp [ChartPairTables.small, hε, h.baseInvU]
  have hpc := fun i j => part_and_quotient_abv_le_one F h (w := v.1) hUpper hsplit i j
  have hqPos2 : (0 : ℝ) < F.q := by have := F.hqGe3; positivity
  have hvAux : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have hBaseTerm : (0 : ℝ) ≤ lagrangeCoeffConstant s.nodeErrorBound * 2 ^ (s.σ.chartDegree2 * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.chartDegree2 * s.β.d + Fintype.card (ExtendedBasisIndex s.σ.g) * s.traceExponentCount) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (one_le_lagrangeCoeffConstant _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.frameScalingBound := by
    unfold WeightedBasisSetup.frameScalingBound
    linarith
  have hR5 : (s.β.r : ℝ) + 2 ≤ s.frameScalingBound := by
    unfold WeightedBasisSetup.frameScalingBound
    linarith
  intro z hz
  simp only [ChartPairTables.selectiveStack, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨ij, rfl⟩) | ⟨ij, rfl⟩)
  · rw [hUpper, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.hUGe3; omega : 1 ≤ F.U))).trans h1
  · simp only [ScaledChartTables.selectiveStack, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.baseInvQ, map_inv₀, hvAux]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.hqGe3; omega : 1 ≤ F.q))).trans h1
    · have hValLeOne : η ∈ selectedBranchLines (C.infinitePlaceQuadruples v) := by rw [← hq, ← hc]; exact hη
      have hEtaLe4 : η ∈ (C.selectedLineFrames hT).parameterData v := hValLeOne
      have hfMem2 : ∀ i, f i ∈ X.indexedComponent i.1.1 := fun i => FrameSystem.mem_of_mem_unit_sublattice ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (ExtendedBasisIndex s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).infinite_place_constraint_coeff_bound (B := s.nodeErrorBound) (D := (8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank)
        (n := s.σ.chartDegree2 * s.β.d) (fun j => (C.extended_frame_values_bounded hfMem2 η j).smul _) (C.line_frame_degree_le η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold WeightedBasisSetup.nodeErrorBound
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.matrixHeight_smul]
        rcases j with i | (_ | _)
        · have hn : (C.eventual_base_mem η).matrixHeight v s.nodeErrorBound ((C.eventual_base_mem η).triv i.1.1 (f i)) ≤ lam i :=
            (FrameSystem.frame_norm_le_norm hEtaLe4 _).trans ((hf i.1).norm_le v i.2)
          have hnNonneg := Frame.matrixHeight_nonneg (η := C.eventual_base_mem η) (v := v) (B := s.nodeErrorBound)
            ((C.eventual_base_mem η).triv i.1.1 (f i))
          simp only [ChartPairSelection.scale_transfer_props, hε, mul_one, ChartFrameData.extendedFrameValues]
          split_ifs with hi
          · subst hi
            rw [map_pow, hvAux]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.hLamBound6) hnNonneg (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, hvAux]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.lam_four_le_exp i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hqPos2.ne', one_pow]
              _ ≤ _ := hM
        · simp only [ChartPairSelection.scale_transfer_props, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [ChartPairSelection.scale_transfer_props, map_one, one_mul, ChartFrameData.extendedFrameValues]
          exact C.line_multiplier_infinite_place_bound hValLeOne _
  · have hq'' : q' ∈ C.infinitePlaceQuadruples v := hq ▸ hq'
    rw [h.isProjective.branch_ratio_eq_of_ne hq''.1]
    refine hq''.2.trans (le_trans ?_ hR5)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem negative_local_log_sum_eq : negativeLocalLogSum (t.convolveMatrix c) (fun v => .inr (F.infiniteLabel v))
    (fun w => F.finiteLabel w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.hUGe3; omega
  have hq : (0 : ℝ) < F.q := by have := F.hqGe3; positivity
  have hfin : ∀ w : FinitePlace X.F, t.convolveMatrix c (F.finiteLabel w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.badLocus _ hl
      rw [hg]
      simp [ChartPairTables.convolveMatrix, ChartPairTables.large, hε, h.baseInvU]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [ChartPairTables.convolveMatrix, h.baseInvU]
  have hinf : ∀ v : InfinitePlace X.F, t.convolveMatrix c (.inr (F.infiniteLabel v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [ChartPairTables.convolveMatrix, ChartPairTables.large, (F.infinite v).1, h.U_eq, h.baseInvQ, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.hqGe3; omega
  rw [negative_log_sum_of_rational_values hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end ChartFrameData.CompatibleScaledChartData

end ArithmeticCore.FrobeniusProjectiveFiltration
