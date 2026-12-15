/- Reading edition
Computes the squared norm after adjoining a leading coordinate equal to one and combines
both terminal conditions with a common pointwise consequence.
-/

import P.Hyperbolicity.A.AdaptedRescalingPolynomialEvaluation
import P.Hyperbolicity.W.WeightedMinorGramComparison
import P.Hyperbolicity.C.ChartDenominatorClearingPart2
import P.Hyperbolicity.T.TangentGradientOrthogonality
import P.Hyperbolicity.D.DerivationFramesAndNonzeroMinorsPart2

noncomputable section

open MvPolynomial Filter Topology

namespace ArithmeticCore.Hyperbolic2.Log2

namespace TerminalPointwiseAssembly

open ArithmeticCore.Hyperbolic2.TerminalPointwiseAssembly (chartValues chart_relation_vanishes finite_bddAbove
  discriminant_ne_zero_on_points fderiv_apply_coord3 differentiableAt_chart_ratio)
open ArithmeticCore.Hyperbolic2.DerivationFrames (exists_minor_ne_zero_of_linear_independent2 linearIndependent_derivation_frame)

theorem norm_sq_cons_one {n : ℕ} (v : ComplexVec n) : normSq2 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + normSq2 v := by
  simp [normSq2, Fin.sum_univ_succ]

theorem combine_terminal_pointwise_inputs (hGram7 : GramExistenceAndDeterminantChange) (hIdem7 : ConeGeometry3) (hPeriodCover : ExistsPeriodRepresentationWithDenominator)
    (hRightTerminal : BranchDerivativeCompatibility) (hPointwise25 : EvaluationBoundOfDomination) : PeriodFrameAvoidingZeroLocus := by
  intro k K _ _ _ _ n Y C ω ε ξ D l ζ h hP hN hh
  obtain ⟨hC, σ, θ, u, hσ, hθ, hu, hDAux2⟩ := hP
  obtain ⟨hξ, hD, hζ, hNAux11, hNSpec6⟩ := hN
  choose c hcx hEvalEq30 using fun j => hDAux2 (D j)
  obtain ⟨β, hβ⟩ := exists_minor_ne_zero_of_linear_independent2 (derivationFrame Y.x D) (linearIndependent_derivation_frame Y hD)
  set s := adaptedRescalingValues (R := C.R) Y.x ξ D c ζ (aeval Y.x h) (columnMinor (derivationFrame Y.x D) β) with hs
  obtain ⟨t, Δ, Z, hDataZ, hS0⟩ := hPeriodCover k K (ImportedVarTag n Y.M C.R) n ξ s ⟨Y⟩ hξ
  choose S₀ hSZero using hS0
  obtain ⟨S, hS, hSZero2⟩ : ∃ S : ImportedVarTag n Y.M C.R → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, evalPolynomialAtParams ξ t (S v) = aeval ξ Δ * s v) ∧ S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases hWitness : v = .frame 0 0
    · subst hWitness
      simp [hs, adaptedRescalingValues, derivationFrame, Y.x_zero, fraction_value_C]
    · simp only [hWitness, ↓reduceIte]
      exact hSZero v
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, adaptedRescalingValues, derivationFrame]
  set w := chartValues Δ S with hw
  have hΔ : ∀ p ∈ Z.periodPoints2, evalAtPointHom p (Polynomial.C Δ) ≠ 0 := fun p hp => discriminant_ne_zero_on_points hDataZ hp
  have hrel : ∀ G : MvPolynomial (ImportedVarTag n Y.M C.R) k, aeval s G = 0 → ∀ p ∈ Z.periodPoints2,
      aeval (w p) G = 0 :=
    fun G hG p hp => chart_relation_vanishes hDataZ hS hG hp
  have hDivBound : ∀ {ι : Type} (e : ι → ImportedVarTag n Y.M C.R) (p : ComplexVec n × ℂ),
      Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (e i))) 1 p = fun i => w p (e i) := by
    intro ι e p
    funext i
    simp only [PeriodRepresentation.ratio_const_of_sq_eq, hw, chartValues, pow_one]
    rw [hDataZ.point_eval_C_delta, point_eval_eq_eval_complexification]
  have hValEqComp : (fun b a => aeval s (liftedFramePolys θ u b a)) = derivationValueFrame ω ε D := by
    rw [aeval_lifted_frame_polys, hsx]
    funext b a
    cases b using Fin.cases with
    | zero => simp [derivationValueFrame, (hu a).2]
    | succ j => simp [derivationValueFrame, hs, adaptedRescalingValues, hEvalEq30 j a]
  have hValAux7 : ∀ p, C.valueFrame (fun i => w p (.frame 0 i)) (fun j r => w p (.lift j r)) =
      fun b a => aeval (w p) (liftedFramePolys θ u b a) := by
    intro p
    rw [aeval_lifted_frame_polys]
    funext b a
    cases b using Fin.cases with
    | zero => simp [Pair.valueFrame, (hu a).1, aeval_def]
    | succ j => simp [Pair.valueFrame, evalFieldCombination, hθ, aeval_def]
  have hZeroAux : ∀ p ∈ Z.periodPoints2, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, chartValues, hSZero2, div_self (hΔ p hp)]
  have hCoord : ∀ p ∈ Z.periodPoints2, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := hDataZ.point_eval_eq_of_residue_eq (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [residue_hom_eq_fraction_value, residue_hom_eq_fraction_value, hS, fraction_value_C]; simp [hs, adaptedRescalingValues, mul_comm]) hp
    have h2 := hΔ p hp
    rw [point_eval_C_eq_eval_map] at h2
    simp only [hw, chartValues, h1, point_eval_C_eq_eval_map, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have hPoint4 : ∀ p ∈ Z.periodPoints2, (fun i => w p (.frame 0 i)) ∈ C.periodPoints2 := by
    intro p hp
    refine (hC _).2 ⟨fun h0 => by simpa [hZeroAux p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (ImportedVarTag.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have hEvalPeriodNe : ∀ p ∈ Z.periodPoints2, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (ImportedVarTag.frame 0) h * X ImportedVarTag.invVar2 - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ ImportedVarTag.frame 0 = Y.x from hsx]
      simp [hs, adaptedRescalingValues, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ ImportedVarTag.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have hZetaHeight : ∀ p ∈ Z.periodPoints2, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X ImportedVarTag.zeta * X ImportedVarTag.zetaInv - 1) (by simp [hs, adaptedRescalingValues, hζ]) p hp
    simp [h0] at h1
  have hDet3 : ∀ p ∈ Z.periodPoints2, columnMinor (fun a i => w p (.frame a i)) β ≠ 0 := by
    intro p hp h0
    have h1 := hrel (columnMinor (fun a i => X (ImportedVarTag.frame a i)) β * X ImportedVarTag.detInvVar - 1) (by
      rw [map_sub, map_mul, map_one, aeval_X]
      rw [aeval_minorDet]
      simp [hs, adaptedRescalingValues, hβ]) p hp
    rw [map_sub, map_mul, map_one, aeval_X] at h1
    rw [aeval_minorDet] at h1
    simp [h0] at h1
  have hdx : ∀ p ∈ Z.periodPoints2, ∀ j i, w p (.frame j.succ i) =
      evalFieldCombination C.field (fun i => w p (.frame 0 i)) (fun r => w p (.lift j r)) i := by
    intro p hp j i
    have h1 := hrel (X (ImportedVarTag.frame j.succ i) -
        ∑ r, X (ImportedVarTag.lift j r) * rename (ImportedVarTag.frame 0) (σ r i)) (by
      simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename]
      rw [show s ∘ ImportedVarTag.frame 0 = Y.x from hsx]
      simp [hs, adaptedRescalingValues, derivationFrame, hcx j i]) p hp
    simp only [map_sub, map_sum, map_mul, aeval_X, aeval_rename, sub_eq_zero] at h1
    rw [h1]
    simp [evalFieldCombination, hσ, aeval_def, Function.comp_def]
  have hNondeg : ∀ p ∈ Z.periodPoints2, ∀ i, partner_orientation_spec (fun a α => algebraMap k ℂ (l i a α))
      (fun a => w p (.frame 0 a))
        (C.valueFrame (fun a => w p (.frame 0 a)) fun j r => w p (.lift j r)) =
        (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (partner_orientation_spec (fun a α => MvPolynomial.C (l i a α)) (fun a => X (ImportedVarTag.frame 0 a))
        (liftedFramePolys θ u) - normalizedCoordPolys k i * X ImportedVarTag.zeta) (by
      rw [map_sub, map_mul, aeval_X, aeval_normalized_coord_polys, sub_eq_zero]
      rw [aeval_weighted_minor_sum]
      simp only [aeval_C, aeval_X]
      rw [hsx, hValEqComp]
      simpa [hs, adaptedRescalingValues] using hNAux11 i) p hp
    rw [map_sub, map_mul, aeval_X, aeval_normalized_coord_polys, sub_eq_zero] at h1
    rw [aeval_weighted_minor_sum] at h1
    simp only [aeval_C, aeval_X] at h1
    rw [hValAux7, ← hCoord p hp]
    exact h1
  have hBounded3 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
      ‖w p (.frame 0 a) * columnMinor (C.valueFrame (fun a => w p (.frame 0 a))
        fun j r => w p (.lift j r)) α‖ ^ 2 ≤
        B * normSq2 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := finite_bddAbove hDataZ hPointwise25 hS (X (ImportedVarTag.frame 0 a) * columnMinor (liftedFramePolys θ u) α)
      (fun i => normalizedCoordPolys k i * X ImportedVarTag.zeta) (by
        simp only [map_mul, aeval_X, aeval_normalized_coord_polys]
        rw [aeval_minorDet]
        rw [hValEqComp]
        simpa [hs, adaptedRescalingValues, derivationFrame] using hNSpec6 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_normalized_coord_polys] at h1
    rw [aeval_minorDet] at h1
    rw [hValAux7, ← hCoord p hp]
    exact h1
  choose B hB using hBounded3
  obtain ⟨B', hB'⟩ := exists_two_sided_gram_bound hGram7 (fun i a α => algebraMap k ℂ (l i a α)) B
  have hinner : ∀ p ∈ Z.periodPoints2, (fun i => w p (.frame 0 i)) ∈ C.openLocus := by
    intro p hp
    have hy := hPoint4 p hp
    obtain ⟨hFibre2, -, -, ⟨hCompat7, hcBound, -⟩, hBoundaryEq⟩ := C.fibre _ hy
    have hB : ∀ a, ∃ c', evalFieldCombination C.field (fun i => w p (.frame 0 i)) c' =
        fun i => w p (.frame a i) := by
      intro a
      cases a using Fin.cases with
      | zero => exact ⟨hCompat7, hcBound⟩
      | succ j => exact ⟨fun r => w p (.lift j r), funext fun i => (hdx p hp j i).symm⟩
    have hframe : C.IsFrame2 (fun i => w p (.frame 0 i)) fun a i => w p (.frame a i) := by
      refine ⟨hy, fun a => ?_, linearIndependent_of_minor_ne_zero hGram7 (hDet3 p hp)⟩
      obtain ⟨c', hc'⟩ := hB a
      change C.IsTangent2 _ (fun i => w p (.frame a i))
      rw [← hc']
      exact hFibre2 c'
    refine ⟨hy, hBoundaryEq.1 fun V hV => ?_⟩
    exact exists_coeffs_of_mem_row_span C.field _ _ hB
      ((((hIdem7 _ _ C.toCone).2.2 _ hy).2.2.1) _ hframe V hV)
  refine ⟨t, Δ, Z, ⟨fun i => complexifyPolynomial (S (.frame 0 i)), fun j r => complexifyPolynomial (S (.lift j r)),
      fun i α => algebraMap k ℂ (l 0 i α), ?_, ?_, ?_, ?_⟩,
    ⟨hDataZ, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, adaptedRescalingValues, derivationFrame]⟩⟩, ?_⟩
  · rw [hSZero2, complexifyPolynomial, Polynomial.map_C, ← hDataZ.1, pow_one]
  · intro p hp
    rw [hDivBound (ImportedVarTag.frame 0) p]
    simp only [hDivBound]
    refine ⟨hinner p hp, hPoint4 p hp, independent_of_weighted_sum_ne_zero hGram7
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [hNondeg p hp 0]
    simpa using hZetaHeight p hp
  · intro U τ hU y hy j
    have hq : (y, τ y) ∈ Z.periodPoints2 := hU.2.2 y hy
    funext i
    have hd := hRightTerminal k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) hDataZ
      (fun i' => hD i' j) (by rw [hS]; simp [hs, adaptedRescalingValues, derivationFrame])
      (by rw [hS]; simp [hs, adaptedRescalingValues, derivationFrame]) U τ hU y hy
    have e0 : (fun z => Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame 0 i))) 1 (z, τ z) i) =
        fun z => evalAt4 (complexifyPolynomial (S (.frame 0 i))) (z, τ z) / eval z Z.additional_joint_input_proof := by
      funext z
      simp [PeriodRepresentation.ratio_const_of_sq_eq]
    have e1 : evalAt4 (complexifyPolynomial (S (.frame j.succ i))) (y, τ y) / eval y Z.additional_joint_input_proof =
        w (y, τ y) (.frame j.succ i) := by
      simpa [PeriodRepresentation.ratio_const_of_sq_eq] using congrFun (hDivBound (ImportedVarTag.frame j.succ) (y, τ y)) i
    rw [fderiv_apply_coord3 (fun i' => by
      simpa [PeriodRepresentation.ratio_const_of_sq_eq] using differentiableAt_chart_ratio Z (complexifyPolynomial (S (.frame 0 i'))) hU hy)]
    rw [e0, hd, e1, hDivBound (ImportedVarTag.frame 0), hDivBound (ImportedVarTag.lift j), hdx _ hq]
  · refine ⟨B', fun p hp W hW => ?_⟩
    subst hW
    rw [hDivBound (ImportedVarTag.frame 0) p]
    simp only [hDivBound]
    rw [← norm_sq_cons_one]
    exact hB' _ _ _ _ (by simp) (hNondeg p hp) fun a α => hB a α p hp
  · intro p hp
    rw [hDivBound (ImportedVarTag.frame 0) p]
    exact hEvalPeriodNe p hp

end TerminalPointwiseAssembly

theorem terminal_pointwise_step : TerminalInput :=
  fun hGram7 hIdem7 _ hPeriodCover hRightTerminal hPointwise25 =>
    TerminalPointwiseAssembly.combine_terminal_pointwise_inputs hGram7 hIdem7 hPeriodCover hRightTerminal hPointwise25

end ArithmeticCore.Hyperbolic2.Log2
