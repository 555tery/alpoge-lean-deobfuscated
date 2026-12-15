/- Reading edition
Computes the squared norm of a vector with a prepended 1 as one plus its squared norm, and
combines initial, common and terminal conditions to avoid the zero locus with period
frames.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.F.FrameMinorPolynomials
import P.Hyperbolicity.C.ChartDenominatorClearingPart2
import P.Hyperbolicity.T.TangentGradientOrthogonality
import P.Hyperbolicity.P.PartnerSumNormBounds

noncomputable section

open MvPolynomial Filter Topology

namespace ArithmeticCore.Hyperbolic2

namespace TerminalPointwiseAssembly

theorem norm_sq_cons_one {n : ℕ} (v : ComplexVec n) : normSq2 (Fin.cons 1 v : Fin (n + 1) → ℂ) = 1 + normSq2 v := by
  simp [normSq2, Fin.sum_univ_succ]

theorem terminal_pointwise_assembly (hGram11 : GramExistenceAndDeterminantChange) (hAuxiliaryResult : RootMonodromy) (hSlopeOne : ExistsPeriodRepresentationWithDenominator)
    (hRightTerminal2 : BranchDerivativeCompatibility) (hCommonPointwise : EvaluationBoundOfDomination) : PeriodFrameAvoidingZeroLocus := by
  intro k K _ _ _ _ n Y C ξ D l ζ h hIdem3 hN hh
  obtain ⟨hξ, hD, hζ, hNAux11, hNSpec6⟩ := hN
  obtain ⟨t, Δ, Z, hDataZ, hS0⟩ := hSlopeOne k K (FrameVariable2 n Y.M) n ξ (frameVariableValue Y.x ξ D ζ (aeval Y.x h))
      ⟨Y⟩ hξ
  choose S₀ hSZero using hS0
  obtain ⟨S, hS, hSZero2⟩ : ∃ S : FrameVariable2 n Y.M → Polynomial (MvPolynomial (Fin n) k),
      (∀ v, evalPolynomialAtParams ξ t (S v) = aeval ξ Δ * frameVariableValue Y.x ξ D ζ (aeval Y.x h) v) ∧
        S (.frame 0 0) = Polynomial.C Δ := by
    refine ⟨fun v => if v = .frame 0 0 then Polynomial.C Δ else S₀ v, fun v => ?_, by simp⟩
    by_cases hWitness : v = .frame 0 0
    · subst hWitness
      simp [frameVariableValue, derivationFrame, Y.x_zero, fraction_value_C]
    · simp only [hWitness, ↓reduceIte]
      exact hSZero v
  set s := frameVariableValue Y.x ξ D ζ (aeval Y.x h) with hs
  have hsx : (fun i => s (.frame 0 i)) = Y.x := by
    funext i
    simp [hs, frameVariableValue, derivationFrame]
  set w := chartValues Δ S with hw
  have hΔ : ∀ p ∈ Z.periodPoints2, evalAtPointHom p (Polynomial.C Δ) ≠ 0 := fun p hp => discriminant_ne_zero_on_points hDataZ hp
  have hrel : ∀ G : MvPolynomial (FrameVariable2 n Y.M) k, aeval s G = 0 → ∀ p ∈ Z.periodPoints2, aeval (w p) G = 0 :=
    fun G hG p hp => chart_relation_vanishes hDataZ hS hG hp
  have hDivBound : ∀ (a : Fin (n + 1)) (p : ComplexVec n × ℂ),
      Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame a i))) 1 p = fun i => w p (.frame a i) := by
    intro a p
    funext i
    simp only [PeriodRepresentation.ratio_const_of_sq_eq, hw, chartValues, pow_one]
    rw [hDataZ.point_eval_C_delta, point_eval_eq_eval_complexification]
  have hZeroAux : ∀ p ∈ Z.periodPoints2, w p (.frame 0 0) = 1 := fun p hp => by
    simp only [hw, chartValues, hSZero2, div_self (hΔ p hp)]
  have hCoord : ∀ p ∈ Z.periodPoints2, (fun j => w p (.coord j)) = p.1 := by
    intro p hp
    funext j
    have h1 := hDataZ.point_eval_eq_of_residue_eq (S := S (.coord j)) (S' := Polynomial.C (Δ * X j))
      (by rw [residue_hom_eq_fraction_value, residue_hom_eq_fraction_value, hS, fraction_value_C]; simp [hs, frameVariableValue, mul_comm]) hp
    have h2 := hΔ p hp
    rw [point_eval_C_eq_eval_map] at h2
    simp only [hw, chartValues, h1, point_eval_C_eq_eval_map, map_mul, map_X, eval_X]
    exact mul_div_cancel_left₀ _ h2
  have hPoint4 : ∀ p ∈ Z.periodPoints2, (fun i => w p (.frame 0 i)) ∈ C.periodPoints2 := by
    intro p hp
    refine (hIdem3 _).2 ⟨fun h0 => by simpa [hZeroAux p hp] using congrFun h0 0, fun G e _ hG => ?_⟩
    have hG' : aeval s (rename (FrameVariable2.frame 0) G) = 0 := by
      rw [aeval_rename]
      exact (congrArg (aeval · G) hsx).trans hG
    have h1 := hrel _ hG' p hp
    rwa [aeval_rename] at h1
  have hEvalPeriodNe : ∀ p ∈ Z.periodPoints2, aeval (fun i => w p (.frame 0 i)) h ≠ 0 := by
    intro p hp h0
    have h1 := hrel (rename (FrameVariable2.frame 0) h * X FrameVariable2.inverse3 - 1) (by
      rw [map_sub, map_mul, aeval_rename, aeval_X, map_one]
      rw [show s ∘ FrameVariable2.frame 0 = Y.x from hsx]
      simp [hs, frameVariableValue, hh]) p hp
    rw [map_sub, map_mul, aeval_rename, aeval_X, map_one] at h1
    rw [show w p ∘ FrameVariable2.frame 0 = fun i => w p (.frame 0 i) from rfl, h0] at h1
    simp at h1
  have hZetaHeight : ∀ p ∈ Z.periodPoints2, w p .zeta ≠ 0 := by
    intro p hp h0
    have h1 := hrel (X FrameVariable2.zeta * X FrameVariable2.zetaInv - 1) (by simp [hs, frameVariableValue, hζ]) p hp
    simp [h0] at h1
  have hNondeg : ∀ p ∈ Z.periodPoints2, ∀ i, partner_orientation_spec (fun a α => algebraMap k ℂ (l i a α)) (fun a => w p
      (.frame 0 a))
      (fun a b => w p (.frame a b)) = (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro p hp i
    have h1 := hrel (partnerPoly (l i) - affineCoordPolynomial k i * X FrameVariable2.zeta) (by
      rw [map_sub, map_mul, aeval_partnerPoly, aeval_affine_coord_polynomial, aeval_X, sub_eq_zero, hsx]
      simpa [hs, frameVariableValue] using hNAux11 i) p hp
    rw [map_sub, map_mul, aeval_partnerPoly, aeval_affine_coord_polynomial, aeval_X, sub_eq_zero, hCoord p hp] at h1
    exact h1
  have hBounded3 : ∀ a α, ∃ B : ℝ, ∀ p ∈ Z.periodPoints2,
      ‖w p (.frame 0 a) * columnMinor (fun b c => w p (.frame b c)) α‖ ^ 2 ≤
        B * normSq2 fun i => (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i * w p .zeta := by
    intro a α
    obtain ⟨B, hB⟩ := finite_bddAbove hDataZ hCommonPointwise hS (X (FrameVariable2.frame 0 a) * frameMinorPoly k α)
      (fun i => affineCoordPolynomial k i * X FrameVariable2.zeta) (by
        simp only [map_mul, aeval_X, aeval_frameMinorPoly, aeval_affine_coord_polynomial]
        exact hNSpec6 a α)
    refine ⟨B, fun p hp => ?_⟩
    have h1 := hB p hp
    simp only [map_mul, aeval_X, aeval_frameMinorPoly, aeval_affine_coord_polynomial] at h1
    rwa [hCoord p hp] at h1
  choose B hB using hBounded3
  obtain ⟨B', hB'⟩ := exists_two_sided_gram_pairing_bound hGram11 (fun i a α => algebraMap k ℂ (l i a α)) B
  obtain ⟨-, -, hRealization⟩ := hAuxiliaryResult n 0 0 Z (fun i => i.elim0)
  obtain ⟨a₀, ha₀⟩ := hRealization.exists
  have hSection2 : ∀ p ∈ Z.periodPoints2, ∃ (U : Set (ComplexVec n)) (τ : ComplexVec n → ℂ), Z.IsLocalSection U τ ∧ p.1 ∈ U ∧ τ
      p.1 = p.2 := by
    intro p hp
    obtain ⟨-, -, τ, hτ, hNormPos, -⟩ := ha₀ p hp
    refine ⟨_, τ, hτ, Metric.mem_ball_self ?_, hNormPos⟩
    have h0 : 0 ≤ normSq2 p.1 := Finset.sum_nonneg fun _ _ => by positivity
    exact pow_pos (div_pos (norm_pos_iff.2 hp.2) (pow_pos (by linarith) _)) _
  have hdiff : ∀ U τ, Z.IsLocalSection U τ → ∀ y ∈ U, ∀ a i,
      DifferentiableAt ℂ (fun z => Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame a i))) 1 (z, τ z) i) y
          := by
    intro U τ hU y hy a i
    simpa [PeriodRepresentation.ratio_const_of_sq_eq, pow_one] using differentiableAt_chart_ratio Z (complexifyPolynomial (S (.frame a i))) hU hy
  have hInitial : ∀ U τ, Z.IsLocalSection U τ → ∀ y ∈ U,
      chartFrame2 (fun z => Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame 0 i))) 1 (z, τ z)) y =
        fun a => Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame a i))) 1 (y, τ y) := by
    intro U τ hU y hy
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [chartFrame2]
    · simp only [chartFrame2, Fin.cons_succ]
      funext i
      rw [fderiv_apply_coord3 (hdiff U τ hU y hy 0)]
      simp only [PeriodRepresentation.ratio_const_of_sq_eq, pow_one]
      exact hRightTerminal2 k K n ξ t Δ Z (D j) j (Y.x i) (S (.frame 0 i)) (S (.frame j.succ i)) hDataZ (fun i'
          => hD i' j)
        (by rw [hS]; simp [hs, frameVariableValue, derivationFrame]) (by rw [hS]; simp [hs, frameVariableValue,
            derivationFrame]) U τ hU y hy
  have htan : ∀ p ∈ Z.periodPoints2, ∀ a, C.IsTangent2 (fun i => w p (.frame 0 i)) fun i => w p (.frame a i)
      := by
    intro p hp a m
    refine Fin.cases ?_ (fun j => ?_) a
    · obtain ⟨e, he⟩ := C.homogeneous m
      rw [gradient_dot_self_of_is_homogeneous he, (hPoint4 p hp).2 m, mul_zero]
    · obtain ⟨U, τ, hU, hpU, hτ⟩ := hSection2 p hp
      have hχ : DifferentiableAt ℂ (fun z => Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame 0 i))) 1 (z,
          τ z)) p.1 :=
        differentiableAt_pi.2 (hdiff U τ hU p.1 hpU 0)
      have hEvalZero : ∀ᶠ z in 𝓝 p.1,
          eval (Z.ratio_const_of_sq_eq (fun i => complexifyPolynomial (S (.frame 0 i))) 1 (z, τ z)) (C.eqn m) = 0 := by
        filter_upwards [hU.1.mem_nhds hpU] with z hz
        rw [hDivBound]
        exact (hPoint4 _ (hU.2.2 z hz)).2 m
      have h1 := gradient_dot_fderiv_eq_zero (C.eqn m) hχ hEvalZero (restrictToVar j)
      have h2 := congrFun (hInitial U τ hU p.1 hpU) j.succ
      simp only [chartFrame2, Fin.cons_succ] at h2
      rw [h2, hτ, hDivBound, hDivBound] at h1
      exact h1
  refine ⟨t, Δ, Z, ⟨1, fun a i => complexifyPolynomial (S (.frame a i)), fun i α => algebraMap k ℂ (l 0 i α),
      ?_, ?_, ?_, ?_⟩,
    ⟨hDataZ, rfl, fun i => ⟨S (.frame 0 i), rfl, by rw [hS]; simp [hs, frameVariableValue, derivationFrame]⟩⟩, ?_⟩
  · rw [hSZero2, complexifyPolynomial, Polynomial.map_C, ← hDataZ.1, pow_one]
  · intro p hp
    simp only [hDivBound]
    refine ⟨hPoint4 p hp, htan p hp, linear_independent_of_minor_pairing_ne_zero hGram11
      (c := fun i α => algebraMap k ℂ (l 0 i α)) (y := fun a => w p (.frame 0 a)) ?_⟩
    rw [hNondeg p hp 0]
    simpa using hZetaHeight p hp
  · intro U τ hU y hy
    exact hInitial U τ hU y hy
  · refine ⟨B', fun p hp => ?_⟩
    simp only [hDivBound]
    rw [← norm_sq_cons_one]
    exact hB' _ _ _ _ (by simp) (hNondeg p hp) fun a α => hB a α p hp
  · intro p hp
    simp only [PeriodFrame.trivialAbelianVariety, hDivBound]
    exact hEvalPeriodNe p hp

end TerminalPointwiseAssembly

open TerminalPointwiseAssembly in
theorem terminal_pointwise_step : TerminalInput :=
  fun hGram11 hAuxiliaryResult hSlopeOne hRightTerminal2 hCommonPointwise => terminal_pointwise_assembly hGram11 hAuxiliaryResult hSlopeOne hRightTerminal2 hCommonPointwise

end ArithmeticCore.Hyperbolic2
