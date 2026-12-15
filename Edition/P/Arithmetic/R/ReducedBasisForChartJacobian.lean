/- Reading edition
For bounded chart frame data, produces reduced bases with positive scales of logarithm at
most an iterated growth times J, each element boundedly represented in the relevant
section spaces.
-/

module
public import P.Arithmetic.C.ChartFrameRationalExpressionBoundsPart2
public import P.Arithmetic.C.ChartTraceAndCharacteristicBounds
public import P.Arithmetic.R.ReducedBasesForBoundedDatumFamilies
public import P.Arithmetic.B.BoundedPluricanonicalBasisConstruction
public import P.Arithmetic.F.FrameSystemReducedIntegralBasis
public import P.Arithmetic.W.WeightedBasisCombinatorialBounds
import all P.Arithmetic.F.FrameSystemReducedIntegralBasis

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace ChartFrameData

variable {s : WeightedBasisSetup} {d : ℕ} {la : s.σ.Γ → ExtendedGridPoint s.σ.g d} {X : Datum3 s.σ.g d}
  {e : Fin (gridDimension s.σ.g d) → X.K} {C : ChartFrameData la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : Good G) (hs : s.PolynomialSizeBound b) (h : C.ChartExpressionBounds J b)
include hG hs h

theorem ChartExpressionBounds.exists_integral_basis_pair_of_bounds (hT : ChartTreeHypotheses) (hd : d ≤ b) (he : X.IsHeightBoundedBasis J e) (hIndexJ : X.size ≤ J)
    (k : PluricanonicalIndex s.σ.g) :
    ∃ (f : Fin (weightSpaceDimension s.σ.g k.1) → X.K) (lam : Fin (weightSpaceDimension s.σ.g k.1) → ℝ),
      IsReducedBasis (X.indexedComponent k.1) ((C.selectedLineFrames hT).levelLattice (X.indexedComponent k.1) k.1) ((C.selectedLineFrames hT).norm s.nodeErrorBound k.1)
        ((jump2^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ jump2^[5] G b) f lam ∧
      ∀ a, X.BoundedSectionRepresentation J e (la s.σ.baseChart) k.1 (jump2^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (jump2^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := jump2^[4] G with hHDef
  have hH : Good H := hG.jump_iterate_step_bounded 4
  have hInd2 : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ jump2^[5] G b := fun n hn hx =>
    hG.le_next_jump_of_billion_iterates (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates hn hx) (by norm_num)
  have hIterAux3 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.iterate_growth_le_tower hij le_rfl
  have hOneLeH : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.iterate_growth_le_tower (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.genus2
  have hgb : s.σ.g ≤ G^[5] b := hG.of_le2 5 hs.model.genus2
  have hdb : d ≤ G^[5] b := hG.of_le2 5 hd
  have hcb : gridCoefficientBound s.σ.g ≤ G^[5] b := eight_mul_degree_fourth_le_iterate hG (i := 0) hg0
  have hKindsBound : k.1 ≤ G^[5] b := index_le_iterate2 hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, hSpan⟩ : ∃ u : Fin (weightSpaceDimension s.σ.g k.1) → X.K,
      (∀ a, X.BoundedSectionRepresentation J e (la s.σ.baseChart) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.indexedComponent k.1 :=
    Datum3.IsFourCanonicalChart.exists_bounded_pluricanonical_basis hG hg hgb hdb hcb he (C.localCharts (s.σ.base 0)) (C.localCharts (s.σ.base 1))
      C.covers (by omega) hKindsBound
  have hs0 : s.PolynomialSizeBound (G^[0] b) := hs
  have hm : weightSpaceDimension s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (weightSpaceDimension_le_iterate hG hgb hKindsBound)
  have hΦ : Nat.card s.LineIndex ≤ H b := hGH 4 (by norm_num) (hs0.card_line_index_le_iterate hG)
  have hB : s.nodeErrorBound ≤ H b := hGH 20 (by norm_num) (hs0.nodeErrorBound_le_iterate hG)
  have hn : s.σ.chartDegree2 * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.val_prod_le_add (hs.model.plane_degree_le_iterate hG (i := 0)) (hG.of_le2 3 hs.branch.degree))
  have hkAux : k.1 ≤ H b := hGH 5 (by norm_num) hKindsBound
  have hMulAux6 : b ≤ H b := hH.le_growth_iterate 1 b
  have hNormComparison : s.σ.chartDegree2 * s.β.d * (k.1 * s.degreeSquaredAddRank) ≤ s.nodeErrorBound := by
    have hk' : k.1 ≤ 8 * s.σ.chartDegree2 + 2 := by
      unfold RectangleRepresentation.chartDegree2
      omega
    have hF : 0 < Fintype.card (ExtendedBasisIndex s.σ.g) := Fintype.card_pos
    unfold WeightedBasisSetup.nodeErrorBound WeightedBasisSetup.traceExponentCount
    calc s.σ.chartDegree2 * s.β.d * (k.1 * s.degreeSquaredAddRank)
        ≤ (s.σ.chartDegree2 * s.β.d + 1) * ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (ExtendedBasisIndex s.σ.g) * (s.σ.chartDegree2 * s.β.d + 1) *
          ((8 * s.σ.chartDegree2 + 2) * s.degreeSquaredAddRank) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.log_discriminant_le_size
    simp only [ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.ChartExpressionBounds J (H^[2] b) := h.mono (hMulAux6.trans (hOneLeH (by norm_num)))
  have hu1 : ∀ a, X.BoundedSectionRepresentation J e (la s.σ.baseChart) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have trivialData2 : ∀ (η : s.LineIndex) a,
      C.HasBoundedChartExpression J (s.lineChart η) (H^[2] b) (((C.selectedLineFrames hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono hMulAux6).triv hG (hs.mono hMulAux6) (s.lineChart η) η hkAux (hu1 a)).mono
      (hG.le_succ_iterate_of_le_jump_level (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have hCardSum2 : ∀ idx20 : s.LineIndex, Nat.card (Fin (weightSpaceDimension s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (hOneLeH (by norm_num))
  have hStepError : ∀ η (γ : Fin (weightSpaceDimension s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.chartDegree2 * s.β.d →
      (scaledHeightSize X.F J).doubleCoverPoly.size (((C.selectedLineFrames hT).frame η).tracePoly
        (∏ a, ((C.selectedLineFrames hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.trace_poly_prod_pow_size_le hG η (κ := Fin (weightSpaceDimension s.σ.g k.1)) (hCardSum2 η)
      (trivialData2 η) (fun a => ((C.pluricanonical_frame_bounds hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (hOneLeH (by norm_num)))).trans
      (hG.le_succ_iterate_of_le_jump_level (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (hOneLeH (by norm_num))
  obtain ⟨f, lam, P, hReductionBound, hf, hP, hLamBound⟩ := FrameSystem.exists_reduced_integral_basis hG (b := H^[3] b)
    (Φ := s.LineIndex) (S := C.selectedLineFrames hT) (E := X.indexedComponent k.1) (k := k.1) (u := u) (B := s.nodeErrorBound)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans hMulAux6)) hNormComparison hdisc (C.pluricanonical_frame_bounds hT k.1) hli hSpan hStepError
  have hQ : jump2^[2] G (H^[3] b) ≤ jump2^[5] G b :=
    hInd2 4 (by norm_num) (hG.le_succ_iterate_of_le_jump_level (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.one_le_size.trans hIndexJ
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, integral_basis_pair_mono hReductionBound ?_ fun v x => FrameSystem.norm_nonneg2 x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have hPLower : ∀ c, (scaledHeightSize X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.le_succ_iterate_of_le_jump_level (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (Datum3.BoundedSectionRepresentation.sum_smul4 hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (hOneLeH (by norm_num))) hPLower fun c => (hu1 c).mono (hOneLeH (by norm_num))).mono ?_
    refine hInd2 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.le_jump_of_billion_iterates (n := 2) (by norm_num) le_rfl).trans (hG.jump_iterate_mono 1 3 _)
  · obtain ⟨hpos, hlog⟩ := hLamBound a
    refine ⟨hpos, hlog.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end ChartFrameData

end ArithmeticCore.FrobeniusProjectiveFiltration
