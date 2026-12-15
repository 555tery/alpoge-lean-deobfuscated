/- Reading edition
Combines nonvanishing, representative, Witt coefficient, and weighted relation results
with numerical estimates to construct auxiliary polynomials modulo sufficiently large
primes.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WeightedBivariateDivisionBounds
import P.Arithmetic.W.WittIdealWeightedRepresentation
import P.Arithmetic.W.WeightedRelationMembership

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (hInitialBound3 renameToZerothCoordinates twistedDerivation depthTwo wittConstCoeff boundedPolyCount_bound embedWittCoordinates firstThreeWittCoeffs isWeightedHomogeneous_pow mem_weight_at_most_of_le9)

namespace wittAuxiliaryFromComponentBounds

theorem auxiliary_bounds_le_prime_threshold {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (combinedStageValue a N + 1 + 2 * N * (degreeBound17 a N + 1)) + 2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) ≤ hCompat8 a N ∧ 30 * a * N ^ 2 ≤ hCompat8 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [combinedStageValue, baseMultiplicity, degreeBound17, hCompat8, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem witt_degree_le_base_multiplicity_mul (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (degreeBound17 a N + 1)) ≤ baseMultiplicity a N * (2 * N * wittDen p a N + 2 * N * k1_2 p N) := by
  have hk : p ≤ 8 * N * k1_2 p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold k1_2
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1_2 p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ baseMultiplicity a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold baseMultiplicity; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [degreeBound17, wittDen, Nat.add_sub_cancel]
  nlinarith [h3]

end wittAuxiliaryFromComponentBounds

open wittAuxiliaryFromComponentBounds in
theorem witt_auxiliary_from_component_bounds : wittAuxiliaryFromComponentBounds := by
  intro h5 h6 h7 hAuxBound hL hGrowth hDSpec hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have hThirtyLe : 30 * a * N ^ 2 < p := (auxiliary_bounds_le_prime_threshold ha hN).2.trans_lt hp
  obtain ⟨hEmbedding, hTriangle2, hRealization, hZeroTerm, hdeg, hFrob⟩ := hW p (PrimeFieldClosure p) a N G m0 ζ
  replace hdeg := hdeg ha (by omega)
  obtain ⟨C0, hCNonneg, hc0, hc1⟩ := h7 p (PrimeFieldClosure p) a N G hG.shape
  obtain ⟨b, hCover3⟩ := hAuxBound p (PrimeFieldClosure p) a N l _ C0 hG.data hG.exists_torsion_mul_eval_ne_zero hCNonneg
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (norm2 (G.map (mapRingHom wittConstCoeff)) (derivative (G.map (mapRingHom wittConstCoeff)))).eval
    (firstThreeWittCoeffs ζ (0, 0) / firstThreeWittCoeffs ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.additional_joint_input_proof
  generalize norm2 (G.map (mapRingHom wittConstCoeff)) (derivative (G.map (mapRingHom wittConstCoeff))) = Δ at hCover3 hdl hdisc
  generalize G.map (mapRingHom wittConstCoeff) = frobeniusPower at hCover3 hCNonneg hc0 hc1
  have hWNeZero := hc0 ▸ hZeroTerm (hG.rel 0) 0 (by norm_num)
  have hAux6 := hc1 ▸ hZeroTerm (hG.rel 0) 1 (by norm_num)
  have hx : firstThreeWittCoeffs ζ (0, 0) ≠ 0 := hG.x0
  have hw : firstThreeWittCoeffs ζ (2, 0) ≠ 0 := hG.w0
  obtain ⟨localData, hMain, hLocalBound3, hLocalSpec, hPoint4⟩ := hL p (PrimeFieldClosure p) a N frobeniusPower b Δ C0 hCover3 hCNonneg
  obtain ⟨hat, hg⟩ := hPoint4 _ hWNeZero hw hdisc
  obtain ⟨q, qs, exists_subgroup_transfer_data, R, R', hComparison2, hS3, hNonzero⟩ := h5 (PrimeFieldClosure p) p a N _ b _ _ hCover3 hThirtyLe _ _
    (MvPolynomial.eval (firstThreeWittCoeffs ζ) (lead p (2 * N) 0) / firstThreeWittCoeffs ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have hBasePos : Condition p a N Δ 0 R R' :=
    ⟨(D.weighted_degree_arithmetic_bounds (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS3.1, (D.weighted_degree_arithmetic_bounds (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS3.2⟩
  obtain ⟨q', hqPrimeData, hqPrimeSpec, ρ, -, hWidthBound, two_mul_dist_le_of_geodesics, hMul7, hScaleLe4, d1, d2, d3⟩ := h6 (PrimeFieldClosure p) p a N _ b _ _ hCover3 hThirtyLe q qs exists_subgroup_transfer_data R R' hComparison2 hBasePos
  obtain ⟨hHerm, hMemQ, hNeZeroOf⟩ := hGrowth p (PrimeFieldClosure p) a N frobeniusPower b Δ C0 hCover3 hCNonneg hThirtyLe q' hqPrimeData hqPrimeSpec ρ R R' hS3 hWidthBound two_mul_dist_le_of_geodesics hMul7 hScaleLe4 d1 d2 d3
  have hNeZeroQ := hNeZeroOf _ hWNeZero hAux6 hw hNonzero
  have hg0 : twistedDerivation p (PrimeFieldClosure p) (renameToZerothCoordinates (PrimeFieldClosure p) (weightedHomogenize a N frobeniusPower)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨hFormAux, α, β, hDivEq2, hα, hβ⟩ := hDSpec p (PrimeFieldClosure p) a N (baseMultiplicity a N) (a * N * (N - 1)) (degreeBound17 a N + 1) Δ hCover3.ne hCover3.hDegEq7
  have e1 : 2 * N * (a * (N - 1)) + homogenizationWeights a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [homogenizationWeights, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, hCastNonneg2, hKPow, hV, hLift11, hPreimageEq, hA, hENonneg, hEBound⟩ := hP p (PrimeFieldClosure p) (homogenizationWeights a N) _ _ _ _ (baseMultiplicity a N) _ _ _ _ _ rfl hg0 localData
    hMain (e1 ▸ hLocalBound3) (e1 ▸ hLocalSpec) hHerm hFormAux hMemQ (witt_degree_le_base_multiplicity_mul p ha hN)
  have e2 : baseMultiplicity a N * (2 * N * wittDen p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * degreeBound17 a N) := by
    unfold degreeBound17 wittDen; ring
  rw [e2] at hV hA hENonneg hEBound
  obtain ⟨u, hu⟩ : ∃ u, baseMultiplicity a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold baseMultiplicity; positivity) (by omega))
  obtain ⟨v, hWitness⟩ : ∃ v, baseMultiplicity a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ hCover3.hDegEq7)
  have hPairNondeg : combinedStageValue a N = u + 1 + v + degreeBound17 a N := by unfold combinedStageValue; rw [hWitness]
  have e3 : p * baseMultiplicity a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [e3] at hA hENonneg hEBound
  rw [hWitness, hu, show u + 1 + v + (degreeBound17 a N + 1) - (u + 1) = v + degreeBound17 a N + 1 by omega] at hα
  rw [hWitness] at hβ hDivEq2
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * degreeBound17 a N) - p * (2 * N * (degreeBound17 a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have hAlphaP := isWeightedHomogeneous_pow hα p
  have hPSpec : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (p * (2 * N * combinedStageValue a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert hAlphaP.mul hA using 1
      rw [hPairNondeg]; ring
    · convert (isWeightedHomogeneous_pow hβ p).mul hV using 1
      rw [hPairNondeg]; ring
  have hPrime6 : MvPolynomial.X (2, 0) ^ (p * (2 * N * (degreeBound17 a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (combinedStageValue a N + 1) + -(α ^ p * hCastNonneg2) * renameToZerothCoordinates (PrimeFieldClosure p) (weightedHomogenize a N frobeniusPower) ^ p +
        -(α ^ p * hKPow) * wittFirstCoordinatePolynomial p a N frobeniusPower C0 := by
    have h := congrArg (· ^ p) hDivEq2
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (baseMultiplicity a N) p, mul_comm (2 * N * (degreeBound17 a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, hPairNondeg, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * hPreimageEq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hKappaBound : ∀ (e : ℕ) (E : hInitialBound3 (PrimeFieldClosure p)), E.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) e →
      e ≤ p * (2 * N * (combinedStageValue a N + 1 + degreeBound17 a N)) →
      embedWittCoordinates (PrimeFieldClosure p) E ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 ((2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine mem_weight_at_most_of_le9 (hdeg e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : hInitialBound3 (PrimeFieldClosure p)} {j : ℕ}, E.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * degreeBound17 a N) - j) →
      embedWittCoordinates (PrimeFieldClosure p) (-(α ^ p * E)) ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 ((2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (hKappaBound _ _ (hAlphaP.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [hPairNondeg]; ring
  have hNatDegEq := hKappaBound _ _ hPSpec (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (embedWittCoordinates (PrimeFieldClosure p)) hPrime6
  rw [← hc0, ← hc1] at heq
  simp only [map_add (embedWittCoordinates (PrimeFieldClosure p)) (_ + _), map_add (embedWittCoordinates (PrimeFieldClosure p)) (V * _), map_mul (embedWittCoordinates (PrimeFieldClosure p)) (-_),
    map_mul (embedWittCoordinates (PrimeFieldClosure p)) V, map_mul (embedWittCoordinates (PrimeFieldClosure p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [hEmbedding 0 (by norm_num), hEmbedding 1 (by norm_num), ← hFrob,
    show embedWittCoordinates (PrimeFieldClosure p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (boundedPolyCount_bound 2 0) by simp [embedWittCoordinates, D.firstThreeIndices]] at heq
  have hk := (auxiliary_bounds_le_prime_threshold ha hN).1
  refine ⟨embedWittCoordinates _ (α ^ p * A + β ^ p * V), mem_weight_at_most_of_le9 hNatDegEq (Nat.cast_le.2 (by omega)), ?_,
    hF p (PrimeFieldClosure p) (wittRelationValues p (PrimeFieldClosure p) a N G m0) (wittConstCoeff m0) _ _ _ _ _ _ _ _ hG.m0' hTriangle2 hNatDegEq
      (hKappaBound _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE hENonneg) (hE hEBound) heq (by omega) hk, ?_⟩
  · refine mem_weight_at_most_of_le9 (hdeg _ _ hPSpec).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [hRealization]
    intro h
    have h' := congrArg (MvPolynomial.eval (firstThreeWittCoeffs ζ)) hPrime6
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, hWNeZero, hAux6, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, hLift11 _ hWNeZero] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hNeZeroQ)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end ArithmeticCore.EffectiveDiophantineBounds
