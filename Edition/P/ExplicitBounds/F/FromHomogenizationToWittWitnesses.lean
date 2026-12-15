/- Reading edition
Combines the homogenized nonvanishing hypothesis with a numerical weight estimate and
compatibility of coordinate embeddings to establish the single Witt witness statement.
-/

import P.ExplicitBounds.P.PointwiseNonvanishingTowerApproximation
import P.ExplicitBounds.B.BoundedTowerApproximation
import P.ExplicitBounds.F.FirstTwoWeightedWittCoordinates
import P.ExplicitBounds.D.DehomogenizedCurveDerivativeBounds
import P.ExplicitBounds.L.LiftedCurveDerivationAndChartIdentities
import P.ExplicitBounds.W.WeightedWittCurveAuxiliaryConstruction
import P.ExplicitBounds.W.WeightedWittRelationDecomposition
import P.ExplicitBounds.P.ProductsOfWittWitnessesAcrossEmbeddings

noncomputable section
namespace ArithBounds.Curves2
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

private theorem weight_at_most_mono7 {p : ℕ} {K : Type} [CommRing K] {ω : Fin 5 → ℝ} {x y : ℝ} (h : x ≤ y) :
    weightAtMost p fiveVariableWittDepth K ω x ≤ weightAtMost p fiveVariableWittDepth K ω y :=
  MvPolynomial.restrictSupport_mono K fun _ hu => le_trans hu h

private theorem witt_decomposition_bound_le_cutoff {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * discriminantPower a N * (a * N * (N - 1)) + 3 * witnessWeightBound a N + 2 +
        (discriminantPower a N * (a * N * (N - 1)) + witnessWeightBound a N) ≤
      relationWeightCutoff a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [relationWeightCutoff, witnessWeightBound, discriminantPower, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  nlinarith [Nat.mul_le_mul_left a (show M ≤ (M + 1) ^ 2 by nlinarith)]

private theorem embed_lift_binary_eq_aeval {K : Type} [CommRing K]
    (f : MvPolynomial (Fin 2) K) :
    embedCurveWittCoordinates K (renameToZerothCoordinates2 K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval
        ![MvPolynomial.X (wittCoordinateIndex 0 0), MvPolynomial.X (wittCoordinateIndex 2 0)] f := by
  have h : (embedCurveWittCoordinates K).comp ((renameToZerothCoordinates2 K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval
        ![MvPolynomial.X (wittCoordinateIndex 0 0), MvPolynomial.X (wittCoordinateIndex 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [embedCurveWittCoordinates, renameToZerothCoordinates2, curveVariableEmbedding]
  exact DFunLike.congr_fun h f

theorem witt_witness_of_homogenization (h : TowerNonvanishingStatement) : SingleWittWitnessStatement := by
  intro a N p _ hp G m0 ζ α β lam hG hD hFormAux2 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.one_le
  have hN : 2 ≤ N := hD.two_le
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    simp only [relationWeightCutoff, witnessWeightBound, discriminantPower]
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)),
      Nat.zero_le (a ^ 2 * N ^ 4)]
  set mappedG := G.map (MvPolynomial.map (wittReduction (p := p) (K := PrimeFieldClosure p)))
  set Δ := ArithmeticCore.D.normInAdjoinRoot mappedG (derivative mappedG)
  set ξ := curveWittCoordinateValues ζ
  have hw := weighted_homogeneous_curve_embedding hG
  obtain ⟨C0, cAux, hc0, hc1, hCAux⟩ := exists_witt_coordinate_correction (p := p) (K := PrimeFieldClosure p) hw
  have hL : WittCurveData p (PrimeFieldClosure p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, hFormAux2, cAux, hc1, hCAux⟩
  obtain ⟨b, hA⟩ := exists_auxiliary_curve_data hL
  have hDeltaHomogeneous : Δ.IsHomogeneous (a * N * (N - 1)) := by
    have := upper_companion_is_homogeneous hD.polyData
      (is_homogeneous_derivative_coeff hD.polyData)
      (fun _ hi => derivative_coeff_eq_zero_of_weight_lt2 hD.polyData hi)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at this
  have hW : curveWittCoefficient p (PrimeFieldClosure p) G 0 = renameToZerothCoordinates2 (PrimeFieldClosure p)
      (threeVariableEmbedding mappedG) := by
    rw [curveWittCoefficient, hc0, map_curve_embedding]
  have hEvalAtXiZero : MvPolynomial.eval ξ (renameToZerothCoordinates2 (PrimeFieldClosure p) (threeVariableEmbedding mappedG)) = 0 := by
    rw [← hW]; exact curve_witt_coeff_eval_eq_zero G m0 ζ (hrel 0) 0 (by norm_num)
  have hRelAtZero := curve_witt_coeff_eval_eq_zero G m0 ζ (hrel 0) 1 (by norm_num)
  have hx' : ξ (0, 0) ≠ 0 := hx
  have hDeltaEvalNeZero : MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)] Δ ≠ 0 := hΔ
  obtain ⟨localData, hMain, hLocalBound, hLocalSpec, hPoints⟩ := lifted_curve_chart_nonvanishing hL hw hA hDeltaHomogeneous ξ
  obtain ⟨hat, hTransferAux, hg⟩ := hPoints hEvalAtXiZero hx' hDeltaEvalNeZero
  obtain ⟨q, qs, hQsSpec, R, R', hComparison, hS, hPowNeZero⟩ := exists_nonvanishing_tower_approx hA h12 hat hTransferAux
    (t1 := MvPolynomial.eval ξ (wittTMinor p) / ξ (0, 0) ^ (2 * p))
  have hSAtZero : HasRemainderWeightBounds p a N 0 R R' :=
    ⟨hS.1.mono (by omega), hS.2.mono (by omega)⟩
  obtain ⟨q', qPrimeData, hQPrimeSpec, hQDeg, hq', hQBound, hQSpec⟩ := exists_bounded_tower_approximation hA h12 hComparison hSAtZero
  obtain ⟨herm, hMemQ, hNeZeroOf⟩ :=
    h p (PrimeFieldClosure p) a N G C0 b hL h12 hA q' qPrimeData hQPrimeSpec R R' hQDeg hS hq' hQBound hQSpec
  have hNeZeroAtXi := hNeZeroOf ξ hEvalAtXiZero hRelAtZero hx' hDeltaEvalNeZero hPowNeZero
  have hg0 : correctedWittSDerivation p (PrimeFieldClosure p) (renameToZerothCoordinates2 (PrimeFieldClosure p)
      (threeVariableEmbedding mappedG)) ≠ 0 := by
    intro h0; apply hg; rw [h0, map_zero]
  obtain ⟨P, A, auxPoly, hPAux, hPSpec, hPCondition, hPrime, hUpper, hAuxBound5, hAuxCondition⟩ :=
    exists_weighted_witt_auxiliaries ha (by omega) hg0 localData hMain hLocalBound hLocalSpec herm hDeltaHomogeneous hMemQ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCastDivBound := embed_mem_both_weight_bounds ha hPSpec
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp0.ne'] at hCastDivBound
  have hWeightedHomogeneous : ∀ (e : ℕ) (E : CurveWittPolynomial (PrimeFieldClosure p)),
      E.IsWeightedHomogeneous (curveWittWeights a p) e →
      e ≤ p * (discriminantPower a N * (a * N * (N - 1)) + witnessWeightBound a N) →
      embedCurveWittCoordinates (PrimeFieldClosure p) E ∈ weightAtMost p fiveVariableWittDepth (PrimeFieldClosure p) 1
        ((discriminantPower a N * (a * N * (N - 1)) + witnessWeightBound a N : ℕ) : ℝ) := by
    intro e E hE he
    refine weight_at_most_mono7 ?_ (embed_mem_both_weight_bounds ha hE).2
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have heq := congrArg (embedCurveWittCoordinates (PrimeFieldClosure p)) hPrime
  simp only [map_mul, map_pow, map_add] at heq
  rw [embed_lift_binary_eq_aeval, ← hW, embed_curve_witt_coefficient G m0,
    embed_curve_witt_coefficient G m0, pow_mul (embedCurveWittCoordinates (PrimeFieldClosure p) (MvPolynomial.X (0, 0))),
    ← frobeniusLift_X3] at heq
  have hFormBound := mem_frobenius_span_sup_relations hm (witt_bezout_equation_coeff_zero G m0) hDeltaHomogeneous hFormAux2
    hCastDivBound.2 (hWeightedHomogeneous _ A hUpper (Nat.sub_le _ _)) (hWeightedHomogeneous _ auxPoly hAuxBound5 (Nat.sub_le _ _))
    (hWeightedHomogeneous _ hPAux hAuxCondition (Nat.sub_le _ _)) heq (k := relationWeightCutoff a N)
    (by unfold relationWeightCutoff; omega) (witt_decomposition_bound_le_cutoff ha hN)
  refine ⟨embedCurveWittCoordinates (PrimeFieldClosure p) P, weight_at_most_mono7 ?_ hCastDivBound.2, hCastDivBound.1, hFormBound, ?_⟩
  · exact_mod_cast (by unfold relationWeightCutoff; omega : witnessWeightBound a N ≤ _)
  · rw [eval_embed_curve_witt_coordinates, hPCondition _ hEvalAtXiZero]
    exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hNeZeroAtXi)

end ArithBounds.Curves2
