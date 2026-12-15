/- Reading edition
Combines a numerical multiplicity bound, compatibility of variable renaming with
evaluation, and homogeneity of adjoin-root norms to establish a conditional arithmetic
reduction.
-/

import P.Arithmetic.W.WittLiftEvaluationAndDerivation
import P.Arithmetic.E.EmbeddingProductNonvanishing
import P.Arithmetic.W.WittSystemEmbeddingCompatibility
import P.Arithmetic.W.WittIdealWeightedRepresentation
import P.Arithmetic.W.WeightedRelationMembership
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm

noncomputable section
namespace ArithmeticCore.D
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

theorem multiplicity_terms_le_aux_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * baseMultiplicity a N * (a * N * (N - 1)) + 3 * degreeBound17 a N + 2 + (baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N) ≤ hCompat8 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [baseMultiplicity, degreeBound17, hCompat8, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem eval_rename_zeroth_coordinates {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    embedWittCoordinates K (renameToZerothCoordinates K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (boundedPolyCount_bound 0 0), MvPolynomial.X (boundedPolyCount_bound 2 0)] f := by
  have h : (embedWittCoordinates K).comp ((renameToZerothCoordinates K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (boundedPolyCount_bound 0 0), MvPolynomial.X (boundedPolyCount_bound 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [embedWittCoordinates, renameToZerothCoordinates, firstThreeIndices]
  exact DFunLike.congr_fun h f

theorem arithmetic_reduction_of_norm_laws (hW : wittCoordinateCompatibility) (hP : weightedRelationConstruction) (hF : boundedRelationSpaceMembership)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (BinaryPolynomial K)[X]), WeightedMonicForm a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (normInAdjoinRoot G H).IsHomogeneous (N * w)) : AuxiliaryAssemblyStatement := by
  intro h0 _ _ _ _ _ h5 hDepthExpLower h7 hAuxBound hGrowth hAux hTen hEleven hAlpha a N p _ hp G m0 ζ α β lam hG hD hHeightNonpos hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold hCompat8 degreeBound17 baseMultiplicity
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, hEstimate, hEmbedding, hTriangle, hEval, hHouseZero, hHomogMonic, hFrob⟩ := hW p (PrimeFieldClosure p) a N G m0 ζ hG
  obtain ⟨C0, hC0Prop, hc0, hc1, hC0Rest⟩ := h7 p (PrimeFieldClosure p) a (a * N) (embedCurveThreeVars G) hhom
  have hLift : Lift p (PrimeFieldClosure p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, hHeightNonpos, hC0Prop, hc1, hC0Rest⟩
  obtain ⟨b, hbBound⟩ := hAuxBound p (PrimeFieldClosure p) a N G C0 hLift
  have hResHomog : (normInAdjoinRoot (G.map (MvPolynomial.map wittConstCoeff)) (derivative (G.map (MvPolynomial.map wittConstCoeff)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (PrimeFieldClosure p) a N (a * (N - 1)) _ _ hD.form (isHomogeneous_coeff_derivative hD.form)
      (coeff_derivative_eq_zero_of_lt hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have hEvalZero : MvPolynomial.eval (firstThreeWittCoeffs ζ) (renameToZerothCoordinates (PrimeFieldClosure p) (embedCurveThreeVars (G.map (MvPolynomial.map wittConstCoeff)))) = 0 := by
    have h := hHouseZero (hrel 0) 0 (by norm_num)
    unfold ternaryWittCoeff at h
    rwa [hc0, hEstimate] at h
  have hHouseApp := hHouseZero (hrel 0) 1 (by norm_num)
  have hx' : firstThreeWittCoeffs ζ (0, 0) ≠ 0 := hx
  have hEvalPair : MvPolynomial.eval ![firstThreeWittCoeffs ζ (0, 0), firstThreeWittCoeffs ζ (2, 0)]
      (normInAdjoinRoot (G.map (MvPolynomial.map wittConstCoeff)) (derivative (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 := hΔ
  obtain ⟨localData, hMain, hLocalBound, hLocalSpec, hPoint⟩ := polynomial_identities p (PrimeFieldClosure p) a N G C0 b (firstThreeWittCoeffs ζ) hLift hhom hbBound hResHomog
  obtain ⟨hat, hHatSpec, hg⟩ := hPoint hEvalZero hx' hEvalPair
  obtain ⟨q, qs, hTransfer, R, R', hComparison, hS, hPowNeZero⟩ := h5 (PrimeFieldClosure p) p a N _ b _ _ hbBound h12 _ _
    (MvPolynomial.eval (firstThreeWittCoeffs ζ) (HeightSizeComparisons p) / firstThreeWittCoeffs ζ (0, 0) ^ (2 * p)) hat hHatSpec
  have hBaseCase : Condition p a N 0 R R' :=
    ⟨(h0 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS.1, (h0 (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS.2⟩
  obtain ⟨q', hqPrimeData, hqPrimeSpec, hQDeg, hq', hQBound, hQSpec⟩ := hDepthExpLower (PrimeFieldClosure p) p a N _ b _ _ hbBound h12 q qs hTransfer R R' hComparison hBaseCase
  obtain ⟨hNonzeroData, hNonzeroAux, hNeZeroOf⟩ := hGrowth p (PrimeFieldClosure p) a N G C0 b hLift h12 hbBound q' hqPrimeData hqPrimeSpec R R' hQDeg hS hq' hQBound hQSpec
  have hNeZero := hNeZeroOf (firstThreeWittCoeffs ζ) hEvalZero hHouseApp hx' hEvalPair hPowNeZero
  have hg0 : twistedDerivation p (PrimeFieldClosure p) (renameToZerothCoordinates (PrimeFieldClosure p) (embedCurveThreeVars (G.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, standardEnv, termModelEnv, hPSpec, hPSpecAlt, hPrime, hA, hENonneg, hEBound⟩ := hP p (PrimeFieldClosure p) a N (a * N * (N - 1)) _ (ternaryWittCoeff p (PrimeFieldClosure p) G 1)
    (homogenizedWittRelation p a N q' hqPrimeData hqPrimeSpec) _ hAux hTen hEleven ha (by omega) hg0 localData hMain hLocalBound hLocalSpec hNonzeroData hResHomog hNonzeroAux
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hHomogRel := hHomogMonic ha _ P hPSpec
  have hDivEq : ((p * degreeBound17 a N : ℕ) : ℝ) / p = degreeBound17 a N := by
    push_cast; field_simp
  rw [hDivEq] at hHomogRel
  have hHomogStep : ∀ (e : ℕ) (E : hInitialBound3 (PrimeFieldClosure p)), E.IsWeightedHomogeneous (hWidth a p) e →
      e ≤ p * (baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N) →
      embedWittCoordinates (PrimeFieldClosure p) E ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 ((baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N : ℕ) : ℝ) := by
    intro e E hE he
    refine mem_weight_at_most_mono4 (hHomogMonic ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have hEmbeddingSpec : embedWittCoordinates (PrimeFieldClosure p) (renameToZerothCoordinates (PrimeFieldClosure p) (embedCurveThreeVars (G.map (MvPolynomial.map wittConstCoeff)))) =
      (wittRelationValues p (PrimeFieldClosure p) G m0 0).coeff 0 := by
    rw [← hEmbedding 0 (by norm_num)]
    unfold ternaryWittCoeff
    rw [hc0, hEstimate]
  have heq := congrArg (embedWittCoordinates (PrimeFieldClosure p)) hPrime
  simp only [map_mul, map_pow, map_add] at heq
  rw [eval_rename_zeroth_coordinates, hEmbeddingSpec, hEmbedding 1 (by norm_num), pow_mul (embedWittCoordinates (PrimeFieldClosure p) (MvPolynomial.X (0, 0))), ← hFrob] at heq
  have hFApplied := hF p (PrimeFieldClosure p) (wittRelationValues p (PrimeFieldClosure p) G m0) (wittConstCoeff m0) _ (embedWittCoordinates _ P) (embedWittCoordinates _ A) (embedWittCoordinates _ standardEnv) (embedWittCoordinates _ termModelEnv)
    (a * N * (N - 1)) (baseMultiplicity a N) (degreeBound17 a N) (baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N) (hCompat8 a N) hAlpha hm hTriangle hResHomog hHeightNonpos
    hHomogRel.2 (hHomogStep _ A hA (Nat.sub_le _ _)) (hHomogStep _ standardEnv hENonneg (Nat.sub_le _ _)) (hHomogStep _ termModelEnv hEBound (Nat.sub_le _ _)) heq
    (by unfold hCompat8; omega) (multiplicity_terms_le_aux_bound ha hN)
  refine ⟨embedWittCoordinates _ P, mem_weight_at_most_mono4 hHomogRel.2 (by exact_mod_cast (by unfold hCompat8; omega : degreeBound17 a N ≤ hCompat8 a N)), hHomogRel.1,
    hFApplied, ?_⟩
  rw [hEval, hPSpecAlt _ hEvalZero]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hNeZero)

theorem arithmetic_reduction : AuxiliaryAssemblyStatement :=
  arithmetic_reduction_of_norm_laws witt_embedding_compat_holds witt_ideal_weighted_repr_holds relation_membership_statement_holds fun _ _ _ _ _ _ _ hG hH hRel => adjoin_root_norm_is_homogeneous hG hH hRel

end ArithmeticCore.D
