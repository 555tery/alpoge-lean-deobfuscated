/- Reading edition
Shows that iterated derivations commute with rational coefficient extension and uses power
series representations to bound the torsion order by 16M⁹ under the forward step
condition.
-/

import Mathlib
import P.AdditionalResults.L.LocalLegendreTorsionDefinitions
import P.AdditionalResults.T.TaylorExpansionOfIsogenyParameters
import P.AdditionalResults.T.TorsionOrderFromParameterRelations
import P.AdditionalResults.T.TaylorHomomorphismsFromDerivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

theorem map_aeval_rat6 {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (f : R →+* S)
    {ι : Type} (g : ι → R) (G : MvPolynomial ι ℚ) :
    f (MvPolynomial.aeval g G) = MvPolynomial.aeval (f ∘ g) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact congrFun (congrArg DFunLike.coe (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S))) a
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p n hp => simp [map_mul, hp]

theorem D_rat_X (k : Fin 5) : D ℚ (MvPolynomial.X k) =
    MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ (MvPolynomial.X k)) := by
  fin_cases k <;> simp [D, e, pCoordinateDerivation, aLambdaTimesLambdaSubOne, lambdaVar, aVar, pVar, qVar, rVar, MvPolynomial.pderiv_X]

theorem derivation_map_int_rat (p : MvPolynomial (Fin 5) ℤ) :
    D ℚ (MvPolynomial.map (algebraMap ℤ ℚ) p) = MvPolynomial.map (algebraMap ℤ ℚ) (D ℤ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.derivation_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, map_add, hp, D_rat_X n]

theorem iterate_derivation_map_int_rat (j : ℕ) (p : MvPolynomial (Fin 5) ℤ) :
    (D ℚ)^[j] (MvPolynomial.map (algebraMap ℤ ℚ) p) =
      MvPolynomial.map (algebraMap ℤ ℚ) ((D ℤ)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivation_map_int_rat, ih]

theorem aeval_iterate_derivation_var_eq {F : Type} [Field F] [CharZero F] (y : Fin 5 → F) (j : ℕ) (i : Fin 5) :
    MvPolynomial.aeval y ((D ℚ)^[j] (MvPolynomial.X i)) =
      MvPolynomial.aeval y ((D ℤ)^[j] (MvPolynomial.X i)) := by
  rw [show (MvPolynomial.X i : FiveVarPoly ℚ) = MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X i) by simp,
    iterate_derivation_map_int_rat, MvPolynomial.aeval_map_algebraMap]

theorem top_valuation_eq_one {F : Type} [Field F] (x : F) (hx : x ≠ 0) :
    (⊤ : ValuationSubring F).valuation x = 1 := by
  have h1 := ((⊤ : ValuationSubring F).valuation_le_one_iff x).2 (ValuationSubring.mem_top x)
  have h2 := ((⊤ : ValuationSubring F).valuation_le_one_iff x⁻¹).2 (ValuationSubring.mem_top _)
  have hm : (⊤ : ValuationSubring F).valuation x * (⊤ : ValuationSubring F).valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem iterate_lambda_var_eq_zero (j : ℕ) : (D ℚ)^[j + 1 + 1] (MvPolynomial.X 0 : FiveVarPoly ℚ) = 0 := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show D ℚ (MvPolynomial.X 0) = 1 from D_lambdaVar ℚ,
    Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero (D ℚ)) j

open Classical in
theorem torsion_order_le_of_taylor_series {F : Type} [Field F] [NumberField F] (N M : ℕ) (relativeMass : F) (y : Fin 5 → F)
    (hForwardStep2 : Core.holdsAfterForwardStep y M) (hy0 : y 0 = relativeMass) (xZeroImage firstSeries secondSeries : PowerSeries F) (xImage : Fin 5 → PowerSeries F)
    (hPhiEq7 : xZeroImage = PowerSeries.C relativeMass + PowerSeries.X)
    (hT : (legendreCurveAt (toLaurentSeries3 xZeroImage)).toAffine.Nonsingular (toLaurentSeries3 firstSeries) (toLaurentSeries3 secondSeries))
    (hOrderEq10 : addOrderOf (Point.some _ _ hT) = N) (hFiveLeN : 5 ≤ N)
    (hTBound3 : ∀ i, toLaurentSeries3 (xImage i) = legendreFiveTuple (toLaurentSeries3 xZeroImage) (AddSubgroup.zmultiples (Point.some _ _ hT)) i)
    (hTSpec7 : ∀ i, xImage i = PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) •
      MvPolynomial.aeval y ((⇑(D ℤ))^[j] (MvPolynomial.X i))) :
    N ≤ 16 * M ^ 9 := by
  let ℓ : LaurentSeries F := toLaurentSeries3 xZeroImage
  let affinePoint : (legendreCurveAt ℓ).toAffine.Point := Point.some _ _ hT
  have hℓ : Transcendental F ℓ := by
    rintro ⟨p, hp0, hp⟩
    apply hp0
    let g : F[X] →+* LaurentSeries F :=
      (HahnSeries.ofPowerSeries ℤ F).comp Polynomial.coeToPowerSeries.ringHom
    have hginj : Function.Injective g :=
      HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective F)
    have hCompC : g.comp Polynomial.C = algebraMap F (LaurentSeries F) := by
      ext c
      simp only [g, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rfl
    have hgq : g (Polynomial.C relativeMass + Polynomial.X) = ℓ := by
      simp only [g, ℓ, hPhiEq7, RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
    have h4 : g (p.comp (Polynomial.C relativeMass + Polynomial.X)) = g 0 := by
      rw [map_zero, Polynomial.comp, Polynomial.hom_eval₂, hCompC, hgq, ← Polynomial.aeval_def]
      exact hp
    rcases Polynomial.comp_eq_zero_iff.1 (hginj h4) with h | ⟨-, h⟩
    · exact h
    · exfalso
      have := congrArg (fun q => q.coeff 1) h
      simp at this
  let E : IntermediateField F (LaurentSeries F) := IntermediateField.adjoin F {ℓ, toLaurentSeries3 firstSeries, toLaurentSeries3 secondSeries}
  have hEllMemE : ℓ ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hxE : toLaurentSeries3 firstSeries ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  have hQTermMemE : toLaurentSeries3 secondSeries ∈ E := IntermediateField.subset_adjoin F _ (by simp)
  let lE : E := ⟨ℓ, hEllMemE⟩
  let xInE : E := ⟨toLaurentSeries3 firstSeries, hxE⟩
  let qInE : E := ⟨toLaurentSeries3 secondSeries, hQTermMemE⟩
  let φ : E →+* LaurentSeries F := (E.val : E →ₐ[F] LaurentSeries F)
  have hE : (legendreCurveAt lE).toAffine.Nonsingular xInE qInE := by
    have := map_nonsingular (legendreCurveAt lE).toAffine (f := φ) Subtype.val_injective xInE qInE
    rw [show (legendreCurveAt lE).toAffine.map φ = legendreCurveAt ℓ by ext <;> simp [legendreCurveAt, legendreA2Coeff, φ, lE]] at this
    exact this.1 hT
  let ThetaCharacteristicBound : (legendreCurveAt lE).toAffine.Point := Point.some xInE qInE hE
  obtain ⟨m, hinj, hMapSpec⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map E (LaurentSeries F) φ lE
  have hMapGenerator : m ThetaCharacteristicBound = affinePoint := by
    obtain ⟨h', e⟩ := hMapSpec xInE qInE hE
    rw [e]; rfl
  have hAddOrder : addOrderOf ThetaCharacteristicBound = N := by
    rw [← addOrderOf_injective m hinj ThetaCharacteristicBound, hMapGenerator]; exact hOrderEq10
  have hMapZmultiples : (AddSubgroup.zmultiples ThetaCharacteristicBound).map m = AddSubgroup.zmultiples affinePoint := by
    rw [AddMonoidHom.map_zmultiples, hMapGenerator]; rfl
  haveI : Finite (AddSubgroup.zmultiples ThetaCharacteristicBound) :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, by omega, hAddOrder ▸ addOrderOf_nsmul_eq_zero ThetaCharacteristicBound⟩).finite_zmultiples
  have hMapIndexedValue : ∀ i, φ (legendreFiveTuple lE (AddSubgroup.zmultiples ThetaCharacteristicBound) i) = legendreFiveTuple ℓ (AddSubgroup.zmultiples affinePoint) i := by
    intro i
    rw [← isogenyParameters_map φ lE m hMapSpec hinj, hMapZmultiples]; rfl
  have hEllTranscendental : Transcendental F lE := fun halg => hℓ (halg.algHom E.val)
  have hgen : IntermediateField.adjoin F ({lE, pointX2 ThetaCharacteristicBound, CyclicIsogenyBounds.V.hInvLogMulLe ThetaCharacteristicBound} : Set E) = ⊤ := by
    apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  refine torsion_order_le_of_param_relations hEllTranscendental ThetaCharacteristicBound N M hAddOrder (by omega) (Point.some_ne_zero hE) hgen ?_
  intro i hi
  obtain ⟨G, hGNonneg, hG, hGSpec⟩ := hForwardStep2 i hi
  refine ⟨G, hGNonneg, hG, ?_⟩
  apply φ.injective
  rw [map_zero, map_aeval_rat6 φ]
  have hPhiCompPair : φ ∘ ![lE, legendreFiveTuple lE (AddSubgroup.zmultiples ThetaCharacteristicBound) i] =
      (HahnSeries.ofPowerSeries ℤ F) ∘ ![xZeroImage, xImage i] := by
    funext k
    fin_cases k
    · rfl
    · simp only [Function.comp_apply, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hMapIndexedValue i]; exact (hTBound3 i).symm
  rw [hPhiCompPair, ← map_aeval_rat6]
  suffices hps : MvPolynomial.aeval ![xZeroImage, xImage i] G = 0 by rw [hps, map_zero]
  let α : FiveVarPoly ℚ →+* F := (MvPolynomial.aeval y : FiveVarPoly ℚ →ₐ[ℚ] F).toRingHom
  obtain ⟨Ψ, hΨ⟩ := (CyclicIsogenyBounds.G.taylor_hom_and_derivative (FiveVarPoly ℚ) F ((D ℚ).restrictScalars ℤ) α).1
  have hPsiXZero : Ψ (MvPolynomial.X 0) = xZeroImage := by
    rw [hΨ, hPhiEq7]
    ext j
    simp only [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X 0)) = _
    rcases j with _ | _ | j
    · simp [hy0]
    · simp [show D ℚ (MvPolynomial.X 0) = 1 from D_lambdaVar ℚ]
    · rw [iterate_lambda_var_eq_zero, map_zero, smul_zero]
      simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  have hMapX2 : Ψ (MvPolynomial.X i) = xImage i := by
    rw [hΨ, hTSpec7 i]
    unfold CyclicIsogenyBounds.G.derivationTaylorSeries
    congr 1
    funext j
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j] (MvPolynomial.X i)) = _
    rw [aeval_iterate_derivation_var_eq]
  have hz : Ψ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G) = 0 := by
    rw [hΨ]
    ext j
    simp only [CyclicIsogenyBounds.G.derivationTaylorSeries, PowerSeries.coeff_mk, map_zero]
    show ((Nat.factorial j : ℚ)⁻¹) • (MvPolynomial.aeval y) ((⇑(D ℚ))^[j]
      (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X i] G)) = _
    rw [hGSpec j, smul_zero]
  rw [map_aeval_rat6 Ψ] at hz
  rwa [show Ψ ∘ ![MvPolynomial.X 0, MvPolynomial.X i] = ![xZeroImage, xImage i] by
    funext k; fin_cases k
    · exact hPsiXZero
    · exact hMapX2] at hz

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound

namespace CyclicIsogenyBounds.L

open Polynomial IntermediateField WeierstrassCurve.Affine TaylorSeriesOrderBound

theorem torsion_order_estimates : hCoordBounds := by
  intro F _ _ _ N M relativeMass x1 yCoord h hLowerBound hLamBound hFiveLeN hOrderEq10 hForwardStep2
  classical
  have hU : HasGoodValuation (⊤ : ValuationSubring F) relativeMass N :=
    ⟨top_valuation_eq_one _ (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (by omega))), top_valuation_eq_one _ three_ne_zero,
      top_valuation_eq_one _ hLowerBound, top_valuation_eq_one _ (sub_ne_zero.2 (Ne.symm hLamBound))⟩
  obtain ⟨⟨hTaylorData, hDA, hTaylorAux, hDegBound9⟩, hTaylorSpec⟩ := torsion_parameter_taylor_expansion F relativeMass x1 yCoord h N ⊤ hFiveLeN hOrderEq10 hU
    (ValuationSubring.mem_top x1) (ValuationSubring.mem_top yCoord)
  have H := hTaylorSpec hTaylorData hDA hTaylorAux hDegBound9
  dsimp only at H
  obtain ⟨-, hPhiEq7, hT, hTaylorCondition, hTBound3, hTSpec7⟩ := H
  exact torsion_order_le_of_taylor_series N M relativeMass _ hForwardStep2 rfl _ _ _ _ hPhiEq7 hT hTaylorCondition hFiveLeN hTBound3 hTSpec7
