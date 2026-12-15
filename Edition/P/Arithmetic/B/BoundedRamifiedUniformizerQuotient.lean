/- Reading edition
Constructs a uniformizer regular at all finite places and establishes a representation at
a ramified place by a quotient with bounded numerator degrees.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework
import P.AdditionalResults.M.MinimalPolynomialDerivativeDenominators
import P.AdditionalResults.D.DimensionDropAtTwoPoints
import P.AdditionalResults.F.FiberSeparatorsAndDerivativeBounds

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

private theorem exists_uniformizer_regular_at_finite_places {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] [coordinateData.V.hasGraphSizeBound AlgNumbers Ω] {t : Ω}
    (ht : Transcendental AlgNumbers t) (v : coordinateData.V.Place2 AlgNumbers Ω) (hWitness : 0 ≤ v.ord2 t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : coordinateData.V.Place2 AlgNumbers Ω, 0 ≤ P.ord2 t → 0 ≤ P.ord2 T := by
  classical
  set E : coordinateData.V.Divisor3 AlgNumbers Ω := (2 * coordinateData.V.genus2 AlgNumbers Ω + 1) • (coordinateData.V.principalDivisorOfFunction AlgNumbers t)⁻ with hEEq2
  have hVanishOfNonneg : ∀ P : coordinateData.V.Place2 AlgNumbers Ω, 0 ≤ P.ord2 t → E P = 0 := fun P hP => by
    have h1 : (coordinateData.V.principalDivisorOfFunction AlgNumbers t)⁻ P = (coordinateData.V.principalDivisorOfFunction AlgNumbers t P)⁻ := rfl
    rw [hEEq2, Finsupp.smul_apply, h1, coordinateData.V.principal_divisor_apply, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (coordinateData.V.genus2 AlgNumbers Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := coordinateData.V.degree_pole_divisor_eq_finrank (k := AlgNumbers) ht
    have : FiniteDimensional AlgNumbers⟮t⟯ Ω := coordinateData.V.finite_dimensional_over_parameter ht
    have h2 : 0 < finrank AlgNumbers⟮t⟯ Ω := finrank_pos
    rw [hEEq2, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := FunctionFields.dimension_sub_two_points hE v v
  have h3 := (coordinateData.V.dim_bounds_sub_place E v).2
  have hnle : ¬ coordinateData.V.combinedStageValue (E - coordinateData.V.point2 v) ≤ coordinateData.V.combinedStageValue (E - coordinateData.V.point2 v - coordinateData.V.point2 v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [coordinateData.V.divisorSpaceDimension] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [coordinateData.V.valuation_eq_of_mem_not_mem_sub_point hT hT', Finsupp.sub_apply, hVanishOfNonneg v hWitness, Finsupp.single_eq_same]
    rfl
  · have hTMem : T ∈ coordinateData.V.combinedStageValue E :=
      coordinateData.V.divisor_space_mono (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := coordinateData.V.mem_riemann_roch_iff_valuation_le.1 hTMem P
    rw [hVanishOfNonneg P hP, WithZero.exp_zero] at this
    exact (coordinateData.V.Place2.order_nonneg_iff_valuation_le_one2 P T).2 this

theorem ramified_place_uniformizer_representation : RamifiedPlaceUniformizerRepresentation := by
  intro K _ _ δ Λ M i Ω _ _ transData y v b e hgen hOver hBranch
  classical
  have : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨transData.t, transData.transcendental, transData.finite⟩⟩
  have : FiniteDimensional AlgNumbers⟮transData.t⟯ Ω := transData.finite
  have ht : FunctionFields.IsSeparatingElement AlgNumbers transData.t := ⟨transData.transcendental, inferInstance⟩
  let w : coordinateData.V.Place2 AlgNumbers Ω := v
  set ψ : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : AlgNumbers[X][X] →+* Ω := eval₂RingHom (aeval transData.t).toRingHom y with hRealization
  have hAevalComp : (aeval transData.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap AlgNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) transData.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have hValueEqEv : ∀ P, value2 ((algebraMap AlgNumbers Ω).comp i) transData.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [hRealization, coe_eval₂RingHom, eval₂_map, hAevalComp]
    rfl
  set gPoly : AlgNumbers[X][X] := M.g.map (mapRingHom ψ) with hgk
  set bPoly : AlgNumbers[X][X] := M.B.map (mapRingHom ψ) with hkMul
  set deltaPoly : AlgNumbers[X] := M.Δ.map ψ with hDeltaPolyDef
  set deltaVal : Ω := aeval transData.t deltaPoly with hDeltaEq7
  have hgm : gPoly.Monic := M.monic.map _
  have hN : gPoly.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev gPoly = 0 := by rw [← hValueEqEv]; exact hgen.1
  have hEvConst : ∀ q : AlgNumbers[X], ev (C q) = aeval transData.t q := fun q => by
    rw [hRealization, coe_eval₂RingHom, eval₂_C]; rfl
  have hValueDelta : value2 ((algebraMap AlgNumbers Ω).comp i) transData.t y (.C M.Δ) = deltaVal := by
    rw [hValueEqEv, Polynomial.map_C, hEvConst]; rfl
  have hDeltaFactor : deltaVal = ev bPoly * ev (derivative gPoly) := by
    obtain ⟨Q, hQ⟩ := M.dvdDerivativeSub
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← hkMul, hEvConst, sub_eq_zero] at this
    rw [this]
    rfl
  have hPsiInjective : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hDeltaPolyNeZero : deltaPoly ≠ 0 := (Polynomial.map_ne_zero_iff hPsiInjective).2 M.ne_zero
  have hDeltaValNeZero : deltaVal ≠ 0 := fun h => transData.transcendental ⟨deltaPoly, hDeltaPolyNeZero, h⟩
  have hYIntegral : IsIntegral (Algebra.adjoin AlgNumbers {transData.t}) y := by
    let ρ : AlgNumbers[X] →+* Algebra.adjoin AlgNumbers {transData.t} :=
      (aeval (⟨transData.t, Algebra.self_mem_adjoin_singleton AlgNumbers transData.t⟩ : Algebra.adjoin AlgNumbers {transData.t})).toRingHom
    refine ⟨gPoly.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin AlgNumbers {transData.t}) Ω).comp ρ = (aeval transData.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (FunctionFields.isIntegral_adjoin_iff_valuation_nonneg ht y).1 hYIntegral
  have hvt : w.1 transData.t ≤ 1 := by
    have h1 : w.1 (transData.t - algebraMap AlgNumbers Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, hOver.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (coordinateData.V.valuation_constant_le_one w b)
  have hvy : w.1 y ≤ 1 := (coordinateData.V.Place2.order_nonneg_iff_valuation_le_one2 w y).1 (hy w ((coordinateData.V.Place2.order_nonneg_iff_valuation_le_one2 w _).2 hvt))
  obtain ⟨T, hTAux2, hIntegers⟩ := exists_uniformizer_regular_at_finite_places transData.transcendental w ((coordinateData.V.Place2.order_nonneg_iff_valuation_le_one2 w _).2 hvt)
  let L := AlgNumbers⟮transData.t⟯
  let evalGen : AlgNumbers[X] →+* L := (aeval (AdjoinSimple.gen AlgNumbers transData.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp evalGen = (aeval transData.t).toRingHom := RingHom.ext fun q => by
    simp [evalGen, ← aeval_algebraMap_apply]
  set gt : L[X] := gPoly.map evalGen with hgt
  have hGtRoot : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have hAdjoinYTop : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective AlgNumbers
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have hMinpolyEq : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map evalGen)
      (minpoly.dvd L y hGtRoot) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, hAdjoinYTop,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative gPoly) := by
    rw [hMinpolyEq, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := FunctionFields.derivative_minpoly_mul_mem_adjoin ht hy hgen.2.1 T hIntegers
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin AlgNumbers {transData.t, y}, ∃ F : AlgNumbers[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [hEvConst, aeval_X]⟩
      · exact ⟨X, by rw [hRealization, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [hEvConst, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨repPoly, hF0⟩ := hrep _ hE
  have hP : deltaVal * T = ev (bPoly * repPoly) := by rw [map_mul, hF0, hDeltaFactor]; ring
  have hEvLeOne : ∀ F : AlgNumbers[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [hRealization, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (coordinateData.V.valuation_aeval_le_one4 w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : AlgNumbers[X][X], ev F ∈ Algebra.adjoin AlgNumbers {transData.t, y} := fun F => by
    rw [hRealization, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton AlgNumbers transData.t)
    · exact Algebra.subset_adjoin (by simp)
  have hOrderSubEq : w.ord2 (transData.t - algebraMap AlgNumbers Ω b) = e := by
    rw [coordinateData.V.ord_eq_neg_of_valuation_eq_exp (n := -(e : ℤ)) hOver.2, neg_neg]
  have hOrderTEqOne : w.ord2 T = 1 := by rw [coordinateData.V.ord_eq_neg_of_valuation_eq_exp hTAux2, neg_neg]
  have hTNeZero : T ≠ 0 := fun h => by simp [h, coordinateData.V.Place2.ord2] at hOrderTEqOne
  have hDeltaRoot : deltaPoly.eval b = 0 := by
    by_contra hNonneg6
    set hzPrimeBound := FunctionFields.derivativeWrt AlgNumbers w.u with hDz
    have hDeltaValuationOne : w.1 deltaVal = 1 := by
      have hDeltaDivision := modByMonic_add_div deltaPoly (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at hDeltaDivision
      have hsplit : deltaVal = algebraMap AlgNumbers Ω (deltaPoly.eval b) +
          (transData.t - algebraMap AlgNumbers Ω b) * aeval transData.t (deltaPoly /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [hDeltaEq7, ← hDeltaDivision]
        simp
      have h1 : w.1 (algebraMap AlgNumbers Ω (deltaPoly.eval b)) = 1 := w.2.2 _ hNonneg6
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, hOver.2]
      refine (mul_le_of_le_one_right' (coordinateData.V.valuation_aeval_le_one4 w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hDerivTLtOne : w.1 (hzPrimeBound transData.t) < 1 := by
      have h0 : transData.t - algebraMap AlgNumbers Ω b ≠ 0 := fun h => by
        have := hOver.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := FunctionFields.valuation_derivative_le w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hOrderSubEq] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hDerivAevalLtOne : ∀ q : AlgNumbers[X], w.1 (hzPrimeBound (aeval transData.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (coordinateData.V.valuation_aeval_le_one4 w hvt _)).trans_lt hDerivTLtOne
    have hD2 : w.1 (hzPrimeBound y) < 1 := by
      have hd := FunctionFields.derivation_aeval_sub_derivative hzPrimeBound gt y
      rw [hGtRoot, map_zero, zero_sub, ← hMinpolyEq, hgy, hMinpolyEq] at hd
      have hsum : w.1 (ev (derivative gPoly) * hzPrimeBound y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval transData.t (gPoly.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (gPoly.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (hDerivAevalLtOne _)
      have : w.1 (deltaVal * hzPrimeBound y) < 1 := by
        rw [hDeltaFactor, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (hEvLeOne _)).trans_lt hsum
      rwa [map_mul, hDeltaValuationOne, one_mul] at this
    let S : Subalgebra AlgNumbers Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (hzPrimeBound f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨coordinateData.V.valuation_constant_le_one w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have hAdjoinLeS : Algebra.adjoin AlgNumbers {transData.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, hDerivTLtOne⟩
      · exact ⟨hvy, hD2⟩)
    have hEvProdMem := hAdjoinLeS (hmem (bPoly * repPoly))
    have hDeltaMem : deltaVal ∈ S := by rw [hDeltaEq7, ← hEvConst]; exact hAdjoinLeS (hmem _)
    rw [← hP] at hEvProdMem
    have hDT : w.1 (hzPrimeBound T) = 1 := by
      obtain ⟨h1, h2⟩ := FunctionFields.valuation_derivative_eq_sub_one w hTNeZero (by rw [hOrderTEqOne, Int.cast_one]; exact one_ne_zero)
      rw [coordinateData.V.Place2.v_eq_sum_V w h1, h2, hOrderTEqOne, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * hzPrimeBound deltaVal) < w.1 (deltaVal * hzPrimeBound T) := by
      rw [map_mul, map_mul, hDeltaValuationOne, hDT, one_mul]
      have hTLeOne : w.1 T ≤ 1 := by rw [hTAux2, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' hTLeOne).trans_lt hDeltaMem.2
    have := hEvProdMem.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      hDeltaValuationOne, hDT, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [value2, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact hDeltaRoot
  set W : AlgNumbers[X] := deltaPoly * (X - Polynomial.C b) with hW
  have hWNeZero : W ≠ 0 := mul_ne_zero hDeltaPolyNeZero (X_sub_C_ne_zero b)
  have hWDegreeLe : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul hDeltaPolyNeZero (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : deltaPoly.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have hAevalW : aeval transData.t W = deltaVal * (transData.t - algebraMap AlgNumbers Ω b) := by simp [hW, hDeltaEq7]
  set R := (bPoly * repPoly) %ₘ gPoly with hR
  have hGNeOne : gPoly ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have hRDegreeLt : R.natDegree < gPoly.natDegree := natDegree_modByMonic_lt _ hgm hGNeOne
  have hEvProdEqEvR : ev (bPoly * repPoly) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (bPoly * repPoly) gPoly]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range gPoly.natDegree, aeval transData.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range gPoly.natDegree, aeval transData.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval transData.t W * h := by
    rw [hRealization, coe_eval₂RingHom, eval₂_eq_sum_range' _ hRDegreeLt, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have hDivDeltaEq : s / deltaVal = T + -((transData.t - algebraMap AlgNumbers Ω b) * h) := by
    have h1 : deltaVal * T = s + deltaVal * (transData.t - algebraMap AlgNumbers Ω b) * h := by rw [hP, hEvProdEqEvR, hsplit, hAevalW]
    rw [div_eq_iff hDeltaValNeZero]
    linear_combination (-1 : Ω) * h1
  have hValHLeOne : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (coordinateData.V.valuation_aeval_le_one4 w hvt _) (pow_le_one' hvy _)
  have hValDivDelta : w.1 (s / deltaVal) = exp (-1) := by
    rw [hDivDeltaEq, w.1.map_add_eq_of_lt_left, hTAux2]
    rw [Valuation.map_neg, map_mul, show w.1 (transData.t - _) = v.1 _ from rfl, hOver.2, hTAux2]
    refine (mul_le_of_le_one_right' hValHLeOne).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have hSMemSpan : s ∈ Submodule.span AlgNumbers
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => transData.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hJLtDelta : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have hRemDegreeLt : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ hWNeZero)).trans_le hWDegreeLe
    rw [aeval_eq_sum_range' hRemDegreeLt, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, hJLtDelta⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgNumbers).1 hSMemSpan
  refine ⟨c, ?_⟩
  rw [hc, hValueDelta]
  exact hValDivDelta

end ArithmeticCore.PlaneModel2
