/- Reading edition
Combines the normalized cubic identity with coordinate nonvanishing to prove that the
derivative in the Legendre parameter of each subgroup coordinate is given by a fixed
polynomial derivation.
-/

import Mathlib
import P.AdditionalResults.S.SubgroupIsogenyCoordinateIdentities
import P.AdditionalResults.S.ShiftedXTranslationSumFormulas
import P.AdditionalResults.A.AffineImageRigidityProof
import P.AdditionalResults.R.RationalFunctionDerivations
import P.AdditionalResults.D.DerivationConstantsAndDifferentiatedCurve

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.V.RatFuncDerivations

open Polynomial

noncomputable section

theorem coordinate_derivation_of_identities (h2b : CyclicIsogenyBounds.V.NormalizedShiftedXCubicIdentity) (h5 : CyclicIsogenyBounds.V.MainBoundStatement) : CyclicIsogenyBounds.V.SubgroupCoordinateDerivation := by
  intro baseField _ _ _ l hLNeZero hLNeOne C _ δ hδ
  have hLSubOneNe : l - 1 ≠ 0 := sub_ne_zero.mpr hLNeOne
  have hcard : 0 < Nat.card C := Nat.card_pos
  have hn : (CyclicIsogenyBounds.legendreSubgroupCard l C : baseField) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hQCubeSubRSq : CyclicIsogenyBounds.Q l C ^ 3 - CyclicIsogenyBounds.R l C ^ 2 ≠ 0 := by
    have h := h5 baseField l hLNeZero hLNeOne C
    simpa [CyclicIsogenyBounds.qCubeSubRSquare, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.legendreFiveTuple] using h
  have hRSqSubQCube : CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3 ≠ 0 := by
    intro h; apply hQCubeSubRSq; linear_combination -h
  have hANormalization : 2 * CyclicIsogenyBounds.a l * l * (l - 1) = 1 := by
    rw [CyclicIsogenyBounds.a]; field_simp
  set alphaCoeff : baseField := (2 * CyclicIsogenyBounds.R l C * δ (CyclicIsogenyBounds.R l C) - 3 * CyclicIsogenyBounds.Q l C ^ 2 * δ (CyclicIsogenyBounds.Q l C)) /
    (6 * (CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3)) with hAFormula
  set betaCoeff : baseField := (2 * CyclicIsogenyBounds.Q l C * δ (CyclicIsogenyBounds.R l C) - 3 * CyclicIsogenyBounds.R l C * δ (CyclicIsogenyBounds.Q l C)) /
    (6 * (CyclicIsogenyBounds.R l C ^ 2 - CyclicIsogenyBounds.Q l C ^ 3)) with hK2Def
  have hDeltaQ : δ (CyclicIsogenyBounds.Q l C) = 2 * CyclicIsogenyBounds.Q l C * alphaCoeff - 2 * CyclicIsogenyBounds.R l C * betaCoeff := by
    rw [hAFormula, hK2Def]; field_simp; ring
  have hDeltaR : δ (CyclicIsogenyBounds.R l C) = 3 * CyclicIsogenyBounds.R l C * alphaCoeff - 3 * CyclicIsogenyBounds.Q l C ^ 2 * betaCoeff := by
    rw [hAFormula, hK2Def]; field_simp; ring
  set ι := algebraMap baseField (RatFunc baseField) with hι
  have hIotaInj : Function.Injective ι := (algebraMap baseField (RatFunc baseField)).injective
  set x : RatFunc baseField := RatFunc.X with hxDef
  set F := algebraMap baseField[X] (RatFunc baseField) (CyclicIsogenyBounds.f l) with hFDef
  set fDerivRat := algebraMap baseField[X] (RatFunc baseField) (derivative (CyclicIsogenyBounds.f l)) with hRewrite16
  set X := CyclicIsogenyBounds.V.weightedPointHeight l C with hLiftEq
  set subgroupLogDerivative := CyclicIsogenyBounds.subgroupLogDerivative l C with hWordCountDef
  set betaRat : RatFunc baseField := ((CyclicIsogenyBounds.legendreSubgroupCard l C : ℕ) : RatFunc baseField) with hBetaDef2
  have hDx : hxBound3 x = 1 := xDerivation_X
  have hDeltaX : expTwoPiIDeriv δ x = 0 := coeffRatDerivation_X δ
  have hdc : ∀ c : baseField, hxBound3 (ι c) = 0 := xDerivation_const
  have hDerivIota : ∀ c : baseField, expTwoPiIDeriv δ (ι c) = ι (δ c) := coeffRatDerivation_const δ
  have hF : F = x * (x - 1) * (x - ι l) := by
    rw [hFDef, CyclicIsogenyBounds.f, map_mul, map_mul, map_sub, map_sub, map_one, RatFunc.algebraMap_X, algebraMap_C_eq]
  have hPairedRowEq : fDerivRat = 3 * x ^ 2 - 2 * (1 + ι l) * x + ι l := by
    rw [hRewrite16, ← xDerivation_algebraMap, ← hFDef, hF]
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hDx, hdc]
    ring
  have hF0 : F ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero ?_
    rw [CyclicIsogenyBounds.f]
    refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
    simpa using X_sub_C_ne_zero (1 : baseField)
  have hM : ∀ z, CyclicIsogenyBounds.M l z = fDerivRat * z + 2 * F * hxBound3 z := by
    intro z; rw [CyclicIsogenyBounds.M, ratFuncDerivative_eq_xDerivation]
  have hV1 : X = x + ι (CyclicIsogenyBounds.p l C) - (fDerivRat * subgroupLogDerivative + 2 * F * hxBound3 subgroupLogDerivative) := by
    rw [← hM]; exact CyclicIsogenyBounds.V.normalized_shiftedX_decomposition_proof baseField l C
  have hV2 : F * hxBound3 X ^ 2 = betaRat * (X ^ 3 - 3 * ι (CyclicIsogenyBounds.Q l C) * X + 2 * ι (CyclicIsogenyBounds.R l C)) := by
    have h := h2b baseField l hLNeZero hLNeOne C
    rw [CyclicIsogenyBounds.normalized_cubic_eq l C hn, ratFuncDerivative_eq_xDerivation] at h
    simp only [map_add, map_sub, map_mul, map_ofNat, aeval_X, aeval_C, aeval_X_pow] at h
    exact h
  have hBetaEq : betaRat = ι (CyclicIsogenyBounds.legendreSubgroupCard l C : baseField) := by rw [hBetaDef2, map_natCast]
  have hBetaNe2 : betaRat ≠ 0 := by
    rw [hBetaEq]; exact (map_ne_zero ι).mpr hn
  have hdn : hxBound3 betaRat = 0 := by rw [hBetaEq]; exact hdc _
  have hDerivBeta : expTwoPiIDeriv δ betaRat = 0 := by rw [hBetaEq, hDerivIota, Derivation.map_natCast, map_zero]
  have hDerivIotaL : expTwoPiIDeriv δ (ι l) = 1 := by rw [hDerivIota, hδ, map_one]
  have ha : 2 * ι (CyclicIsogenyBounds.a l) * ι l * (ι l - 1) = 1 := by
    have h := congrArg ι hANormalization
    simpa only [map_mul, map_sub, map_one, map_ofNat] using h
  have hX1 : hxBound3 X ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := exists_const_of_xDerivation_eq_zero X h0
    have hMLogWord : CyclicIsogenyBounds.M l subgroupLogDerivative = ι (CyclicIsogenyBounds.p l C - c) + ι 1 * x := by
      rw [hM, map_sub, map_one]; linear_combination hV1 - hc
    have := (CyclicIsogenyBounds.V.affine_image_rigidity_proof baseField l hLNeZero hLNeOne subgroupLogDerivative _ _ hMLogWord).2.2
    exact one_ne_zero this
  have heq' : expTwoPiIDeriv δ (ι (CyclicIsogenyBounds.Q l C)) = 2 * ι (CyclicIsogenyBounds.Q l C) * ι alphaCoeff - 2 * ι (CyclicIsogenyBounds.R l C) * ι betaCoeff := by
    rw [hDerivIota, hDeltaQ]; simp only [map_sub, map_mul, map_ofNat]
  have hDerivIotaR : expTwoPiIDeriv δ (ι (CyclicIsogenyBounds.R l C)) = 3 * ι (CyclicIsogenyBounds.R l C) * ι alphaCoeff - 3 * ι (CyclicIsogenyBounds.Q l C) ^ 2 * ι betaCoeff := by
    rw [hDerivIota, hDeltaR]; simp only [map_sub, map_mul, map_ofNat, map_pow]
  have hs1 := exists_bounded_family2 hxBound3 (expTwoPiIDeriv δ) x (ι l) (ι (CyclicIsogenyBounds.p l C)) (ι (CyclicIsogenyBounds.Q l C)) (ι (CyclicIsogenyBounds.R l C)) betaRat
    (ι (CyclicIsogenyBounds.a l)) (ι alphaCoeff) (ι betaCoeff) subgroupLogDerivative X F fDerivRat xDerivation_X (coeffRatDerivation_X δ) (hdc _) hDerivIotaL (hdc _)
    heq' (hdc _) hDerivIotaR hdn hDerivBeta (hdc _) (hdc _) (hdc _)
    (mul_eq_smul_one_of_reverse δ) hF hPairedRowEq hV1 hV2 hX1 hF0 ha
  obtain ⟨z, hzDef⟩ : ∃ z, z = (expTwoPiIDeriv δ X - (ι betaCoeff * X ^ 2 + ι alphaCoeff * X - 2 * ι (CyclicIsogenyBounds.Q l C) * ι betaCoeff) +
      2 * ι (CyclicIsogenyBounds.a l) * x * (x - 1) * hxBound3 X - ι betaCoeff * F * subgroupLogDerivative * hxBound3 X) / (hxBound3 X * F) := ⟨_, rfl⟩
  rw [← hzDef] at hs1
  have hMz : CyclicIsogenyBounds.M l z = ι (alphaCoeff - betaCoeff * CyclicIsogenyBounds.p l C - 2 * CyclicIsogenyBounds.a l * l) + ι (2 * CyclicIsogenyBounds.a l - betaCoeff) * x := by
    rw [hM, hs1]; simp only [map_sub, map_mul, map_ofNat]
  obtain ⟨hSolution, hα, hβ⟩ := CyclicIsogenyBounds.V.affine_image_rigidity_proof baseField l hLNeZero hLNeOne z _ _ hMz
  have hCoeffBEq : betaCoeff = 2 * CyclicIsogenyBounds.a l := by linear_combination -hβ
  have hCoeffAEq : alphaCoeff = 2 * CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C + l) := by linear_combination hα + CyclicIsogenyBounds.p l C * hCoeffBEq
  have hη : expTwoPiIDeriv δ X = (2 * ι (CyclicIsogenyBounds.a l) * X ^ 2 + 2 * ι (CyclicIsogenyBounds.a l) * (ι (CyclicIsogenyBounds.p l C) + ι l) * X -
      2 * ι (CyclicIsogenyBounds.Q l C) * (2 * ι (CyclicIsogenyBounds.a l))) - 2 * ι (CyclicIsogenyBounds.a l) * x * (x - 1) * hxBound3 X +
      2 * ι (CyclicIsogenyBounds.a l) * F * subgroupLogDerivative * hxBound3 X := by
    have hIotaCoeffB : ι betaCoeff = 2 * ι (CyclicIsogenyBounds.a l) := by rw [hCoeffBEq, map_mul, map_ofNat]
    have hIotaCoeffA : ι alphaCoeff = 2 * ι (CyclicIsogenyBounds.a l) * (ι (CyclicIsogenyBounds.p l C) + ι l) := by
      rw [hCoeffAEq, map_mul, map_mul, map_add, map_ofNat]
    rw [hSolution, eq_comm, div_eq_zero_iff] at hzDef
    rcases hzDef with h | h
    · rw [hIotaCoeffA, hIotaCoeffB] at h; linear_combination h
    · exact absurd h (mul_ne_zero hX1 hF0)
  have hCubicIdent := derivative_cubic_identity hxBound3 (ι (CyclicIsogenyBounds.Q l C)) (ι (CyclicIsogenyBounds.R l C)) betaRat X F fDerivRat
    (by rw [hFDef, hRewrite16, xDerivation_algebraMap]) (hdc _) (hdc _) hdn hV2 hX1
  have hDerivIdent := extend_bounded_family hxBound3 (expTwoPiIDeriv δ) x (ι l) (ι (CyclicIsogenyBounds.p l C)) (ι (CyclicIsogenyBounds.Q l C)) betaRat (ι (CyclicIsogenyBounds.a l)) subgroupLogDerivative X F fDerivRat
    xDerivation_X (coeffRatDerivation_X δ) (hdc _) hDerivIotaL hdn (hdc _) (hdc _) (mul_eq_smul_one_of_reverse δ) hF hPairedRowEq hV1 hCubicIdent hη hBetaNe2 ha
  have hKeyEq := hDerivIdent
  rw [← hM, hDerivIota] at hKeyEq
  have hMDerivEq : CyclicIsogenyBounds.M l (expTwoPiIDeriv δ subgroupLogDerivative + ι (CyclicIsogenyBounds.a l) * (hxBound3 X / betaRat + (X + 3 * x - 2 - ι (CyclicIsogenyBounds.p l C)) * subgroupLogDerivative +
      2 * x * (x - 1) * hxBound3 subgroupLogDerivative - 1)) =
      ι (δ (CyclicIsogenyBounds.p l C) - CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C ^ 2 + 2 * l * CyclicIsogenyBounds.p l C + l - CyclicIsogenyBounds.Q l C)) + ι 0 * x := by
    rw [hKeyEq]; simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero]
  have hp := (CyclicIsogenyBounds.V.affine_image_rigidity_proof baseField l hLNeZero hLNeOne _ _ _ hMDerivEq).2.1
  have hDerivP : δ (CyclicIsogenyBounds.p l C) = CyclicIsogenyBounds.a l * (CyclicIsogenyBounds.p l C ^ 2 + 2 * l * CyclicIsogenyBounds.p l C + l - CyclicIsogenyBounds.Q l C) := by
    linear_combination hp
  have hDerivA : δ (CyclicIsogenyBounds.a l) = -(2 * CyclicIsogenyBounds.a l ^ 2 * (2 * l - 1)) := by
    have h := congrArg δ hANormalization
    have hδ2 : δ (2 : baseField) = 0 := by
      have h2 := δ.map_natCast 2
      rwa [Nat.cast_ofNat] at h2
    simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, hδ, hδ2] at h
    linear_combination (CyclicIsogenyBounds.a l) * h - δ (CyclicIsogenyBounds.a l) * hANormalization
  intro i
  fin_cases i
  · show δ l = MvPolynomial.aeval (CyclicIsogenyBounds.legendreFiveTuple l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.lambdaVar ℤ))
    rw [CyclicIsogenyBounds.D_lambdaVar, map_one, hδ]
  · show δ (CyclicIsogenyBounds.a l) = MvPolynomial.aeval (CyclicIsogenyBounds.legendreFiveTuple l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.aVar ℤ))
    rw [CyclicIsogenyBounds.D_aVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.lambdaVar, CyclicIsogenyBounds.legendreFiveTuple, hDerivA]
  · show δ (CyclicIsogenyBounds.P l C) = MvPolynomial.aeval (CyclicIsogenyBounds.legendreFiveTuple l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.pVar ℤ))
    rw [CyclicIsogenyBounds.D_pVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.lambdaVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.aLambdaTimesLambdaSubOne, CyclicIsogenyBounds.legendreFiveTuple, CyclicIsogenyBounds.P, hDerivP, hδ]
    linear_combination -hANormalization
  · show δ (CyclicIsogenyBounds.Q l C) = MvPolynomial.aeval (CyclicIsogenyBounds.legendreFiveTuple l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.qVar ℤ))
    rw [CyclicIsogenyBounds.D_qVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.legendreFiveTuple, CyclicIsogenyBounds.P, hDeltaQ, hCoeffAEq, hCoeffBEq]
    ring
  · show δ (CyclicIsogenyBounds.R l C) = MvPolynomial.aeval (CyclicIsogenyBounds.legendreFiveTuple l C) (CyclicIsogenyBounds.D ℤ (CyclicIsogenyBounds.rVar ℤ))
    rw [CyclicIsogenyBounds.D_rVar]
    simp [CyclicIsogenyBounds.aVar, CyclicIsogenyBounds.pVar, CyclicIsogenyBounds.qVar, CyclicIsogenyBounds.rVar, CyclicIsogenyBounds.legendreFiveTuple, CyclicIsogenyBounds.P, hDeltaR, hCoeffAEq, hCoeffBEq]
    ring

end

end CyclicIsogenyBounds.V.RatFuncDerivations
