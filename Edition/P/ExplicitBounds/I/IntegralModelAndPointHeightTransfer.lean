/- Reading edition
Combines an integral polynomial representative and explicit growth estimates to construct
a bounded model and control point coordinates through the transformed parameter height.
-/

import P.ExplicitBounds.E.ExplicitIntegralDenominatorClearing
import P.ExplicitBounds.P.PositiveDegreeAndNonzeroFibers
import P.ExplicitBounds.S.SmallSeparableSpecialization
import P.ExplicitBounds.S.ShiftedReciprocalMonicTransformation
import P.ExplicitBounds.S.ShiftedMonicPolynomialHouseBounds
import P.ExplicitBounds.B.BoundedDerivativeBezoutRelation
import P.ExplicitBounds.B.BoundedSeparableRootCover
import P.ExplicitBounds.U.UnramifiedSeparableSpecialization
import P.ExplicitBounds.R.ReciprocalParameterFunctionField
import P.ExplicitBounds.R.RootAndFiberCoordinateHeights

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module ArithmeticCore.D

private theorem bivariate_size_bound_mono_height {K : Type} [Field K] [NumberField K] {P : (𝓞 K)[X][X]} {n : ℕ} {Λ Λ' : ℝ}
    (h : HasBivariateSizeBound P n Λ) (hΛ : Λ ≤ Λ') : HasBivariateSizeBound P n Λ' :=
  ⟨h.1, fun k => ⟨(h.2 k).1, fun j => ((h.2 k).2 j).trans hΛ⟩⟩

private theorem iterated_height_bounds_le_ninth_power_mul (δ : ℕ) (hδ : 1 ≤ δ) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ ((δ : ℝ) + 2) ^ 3 * (L + 1) ∧ 0 ≤ ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (L + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) ∧
    ((2 * δ ^ 3 : ℕ) : ℝ) * (((δ : ℝ) + 2) ^ 3 * (((δ : ℝ) + 2) ^ 3 * (L + 1) + 1) +
      Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4)) ≤ 5 * ((δ : ℝ) + 2) ^ 9 * (L + 1) := by
  have hδr : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hThreeLe : (3 : ℝ) ≤ (δ : ℝ) + 2 := by linarith
  have hp : (27 : ℝ) ≤ ((δ : ℝ) + 2) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hThreeLe 3; norm_num at this; linarith
  have hn : ((2 * δ ^ 3 : ℕ) : ℝ) ≤ 2 * ((δ : ℝ) + 2) ^ 3 := by
    push_cast; gcongr; linarith
  have hCastNonneg : (0 : ℝ) ≤ ((2 * δ ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLogLe := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * ((2 * δ ^ 3 : ℕ) : ℝ) +
      4 by positivity)
  have hLogNonneg : 0 ≤ Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) := Real.log_nonneg (by linarith)
  have hPowNine : ((δ : ℝ) + 2) ^ 9 = ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 * ((δ : ℝ) + 2) ^ 3 := by ring
  rw [hPowNine]
  generalize ((δ : ℝ) + 2) ^ 3 = p at *
  generalize Real.log (4 * ((2 * δ ^ 3 : ℕ) : ℝ) + 4) = l at *
  generalize ((2 * δ ^ 3 : ℕ) : ℝ) = n at *
  have hu : 1 ≤ L + 1 := by linarith
  generalize L + 1 = u at *
  have hpu : 1 ≤ p * u := by nlinarith
  have hpp : 27 * p ≤ p * p := by nlinarith
  have hGrowthBound3 : p * (p * u + 1) ≤ 2 * (p * p * u) := by nlinarith
  have hl : l ≤ p * p * u / 2 := by nlinarith
  refine ⟨by positivity, by positivity, by nlinarith, by nlinarith, ?_⟩
  calc n * (p * (p * u + 1) + l) ≤ (2 * p) * (2 * (p * p * u) + p * p * u / 2) :=
        mul_le_mul hn (by linarith) (by positivity) (by positivity)
    _ = 5 * (p * p * p) * u := by ring

private theorem log_shift_add_log_two_le (e δ : ℕ) (he : e ≤ 2 * δ ^ 2 + δ) :
    Real.log (e + 1) + Real.log 2 ≤ 2 * δ + 2 := by
  have heSuccLe : ((e : ℝ) + 1) ≤ 2 * ((δ : ℝ) + 1) ^ 2 := by
    have : (e : ℝ) ≤ 2 * (δ : ℝ) ^ 2 + δ := by exact_mod_cast he
    nlinarith
  have h1 : Real.log (e + 1) ≤ Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
    calc Real.log (e + 1) ≤ Real.log (2 * ((δ : ℝ) + 1) ^ 2) := Real.log_le_log (by positivity) heSuccLe
      _ = Real.log 2 + 2 * Real.log ((δ : ℝ) + 1) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((δ : ℝ) + 1) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (δ : ℝ) + 1 by positivity); linarith
  have h3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  linarith

private theorem absorb_shift_cost_into_sixth_power (δ : ℕ) {A c : ℝ} (hA : 1 ≤ A) (hc : c ≤ 2 * δ + 2) :
    ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 6 * A := by
  have h1 : A + c ≤ ((δ : ℝ) + 2) ^ 2 * A := by
    have h0 : (0 : ℝ) ≤ δ := by positivity
    have e : ((δ : ℝ) + 2) ^ 2 * A = A + ((δ : ℝ) ^ 2 + 4 * δ + 3) * A := by ring
    have h2 : ((δ : ℝ) ^ 2 + 4 * δ + 3) * 1 ≤ ((δ : ℝ) ^ 2 + 4 * δ + 3) * A :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    nlinarith
  calc ((δ : ℝ) + 2) ^ 4 * (A + c) ≤ ((δ : ℝ) + 2) ^ 4 * (((δ : ℝ) + 2) ^ 2 * A) := by gcongr
    _ = ((δ : ℝ) + 2) ^ 6 * A := by ring

private theorem ht_nonneg {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem ht_zero {K : Type} [Field K] [NumberField K] : StatementData.ht (0 : K) = 0 := by
  simp [StatementData.ht, Height.logHeight₁_zero]

theorem exists_model_of_integral_multiple (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgNumbers)
    (G : MvPolynomial (Fin 2) K) (H : ℝ) (hδ : G.totalDegree ≤ δ) (hG : IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i G))
    (hH : ∀ m, StatementData.ht (G.coeff m) ≤ H) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (c : K) (hc : c ≠ 0)
    (hG₀ : G₀.map (algebraMap (𝓞 K) K) = c • G) (L : ℝ) (hL : 0 ≤ L)
    (hCoeffLogHouseLe2 : ∀ monomialIndex, Real.log (max 1 (house ((G₀.coeff monomialIndex : 𝓞 K) : K))) ≤ L) :
    ∃ (M : BoundedMonicModel K δ (5 * (δ + 2) ^ 9 * (L + 1))) (Ω : Type) (_ : Field Ω) (_ : Algebra AlgNumbers Ω)
        (C : DifferentialFunctionFieldChart Ω)
      (y : Ω) (g : ℕ), M.PresentsFunctionField i C y ∧ C.unramifiedAtInfinity ∧ 2 ≤ g ∧ Genus2 Ω g ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j, StatementData.ht (P j) ≤ (δ + 2) ^ 6 * (H + 1) ∨
        ∃ t₀ y₀ : K, evalBivariate (RingHom.id K) t₀ y₀ M.g = 0 ∧ StatementData.ht (P j) ≤
            (δ + 2) ^ 6 * (H + 1 + StatementData.ht t₀) := by
  have hG' := hG
  obtain ⟨hirr, Ω, _, _, x, y, gg, hx, hgen, hxy, hg2, hGenus⟩ := hG
  have halg : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
  set f : 𝓞 K →+* AlgNumbers := i.comp (algebraMap (𝓞 K) K) with hMapDef5
  have hf : Function.Injective f := i.injective.comp halg
  have hfK : Function.Injective (mapRingHom f) := fun p q h => Polynomial.map_injective f hf h
  set F := MvPolynomial.map f G₀ with hFDef
  have hFEq : F = MvPolynomial.C (i c) * MvPolynomial.map i G := by
    rw [hFDef, hMapDef5, ← MvPolynomial.map_map, hG₀, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
  have hIrred : Irreducible F := by
    rw [hFEq]
    exact (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr ((map_ne_zero i).mpr hc)).map
        MvPolynomial.C)).mpr hirr
  have hAevalZero : MvPolynomial.aeval ![x, y] F = 0 := by rw [hFEq, map_mul, hxy, mul_zero]
  have hMapIrred : IrreducibleWithGenusAtLeastTwo (MvPolynomial.map i (G₀.map (algebraMap (𝓞 K) K))) := by
    rw [MvPolynomial.map_map]
    exact ⟨hIrred, Ω, inferInstance, inferInstance, x, y, gg, hx, hgen, hAevalZero, hg2, hGenus⟩
  have hDegPos : 0 < (toIteratedPolynomial G₀).natDegree := by
    have h := nested_natDegree_pos_of_large_height hMapIrred
    rwa [nested_polynomial_map, natDegree_map_eq_of_injective
        (fun p q h => Polynomial.map_injective _ halg h)] at h
  have hDegEq : (toIteratedPolynomial F).natDegree = (toIteratedPolynomial G₀).natDegree := by
    rw [hFDef, nested_polynomial_map, natDegree_map_eq_of_injective hfK]
  have hTotalDegLe : G₀.totalDegree ≤ δ := by
    have h1 : (G₀.map (algebraMap (𝓞 K) K)).totalDegree = G₀.totalDegree := by
      unfold MvPolynomial.totalDegree; rw [MvPolynomial.support_map_of_injective _ halg]
    rw [← h1, hG₀]; exact (MvPolynomial.totalDegree_smul_le c G).trans hδ
  have hDegLe : (toIteratedPolynomial G₀).natDegree ≤ δ := (nested_natDegree_le_totalDegree G₀).trans hTotalDegLe
  have hδ1 : 1 ≤ δ := hDegPos.trans_le hDegLe
  have hHNonneg : 0 ≤ H := by
    have hz : G.coeff (Finsupp.single 0 (δ + 1)) = 0 := by
      apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rw [Finsupp.support_single _ (by omega), Finset.sum_singleton, Finsupp.single_eq_same]
      omega
    have h := hH (Finsupp.single 0 (δ + 1))
    rwa [hz, ht_zero] at h
  obtain ⟨e, he, hlead, hsep⟩ := exists_small_separable_specialization G₀ i δ hTotalDegLe hIrred hDegPos
  obtain ⟨C, hkSqMul, hTangent⟩ := exists_chart_inv_sub_of_irreducible F x y (e : AlgNumbers) hx hgen hAevalZero hIrred
  have hxe : x - (e : Ω) ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero.mp h, ← map_natCast (algebraMap AlgNumbers Ω) e]
    exact isAlgebraic_algebraMap _
  have hTEq : C.t = (x - (e : Ω))⁻¹ := by rw [hkSqMul, map_natCast]
  have htx : (x - (e : Ω)) * C.t = 1 := by rw [hTEq]; exact mul_inv_cancel₀ hxe
  set g := monicShiftedReciprocal δ (e : 𝓞 K) G₀ with hgDef
  have hgMonic : g.Monic := shifted_monic_monic δ _ G₀
  have hgDeg : g.natDegree = (toIteratedPolynomial G₀).natDegree := shifted_monic_natDegree δ _ G₀
  have hw : ∀ k, (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := shifted_monic_coeff_natDegree_le _ hTotalDegLe
  have hsize := shifted_monic_log_house_le G₀ hTotalDegLe hL hCoeffLogHouseLe2 he
  set fieldMap : K →+* Ω := (algebraMap AlgNumbers Ω).comp i with hφ
  have hLeadNe : (toIteratedPolynomial G₀).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt hDegPos)
  have hLeadEval : (toIteratedPolynomial G₀).leadingCoeff.eval₂ (fieldMap.comp (algebraMap (𝓞 K) K)) x =
      aeval x ((toIteratedPolynomial G₀).leadingCoeff.map f) := by
    rw [aeval_def, eval₂_map]; rfl
  have hLeadEvalNe : (toIteratedPolynomial G₀).leadingCoeff.eval₂ (fieldMap.comp (algebraMap (𝓞 K) K)) x ≠ 0 := by
    rw [hLeadEval]; intro h; exact hx ⟨_, (Polynomial.map_ne_zero_iff hf).mpr hLeadNe, h⟩
  set a : Ω := (toIteratedPolynomial G₀).leadingCoeff.eval₂ (fieldMap.comp (algebraMap (𝓞 K) K)) x * C.t ^ δ with hA6
  have ha0 : a ≠ 0 := mul_ne_zero hLeadEvalNe (pow_ne_zero _ (by rw [hTEq]; exact inv_ne_zero hxe))
  have hax : a ∈ AlgNumbers⟮x⟯ := by
    refine mul_mem ?_ (pow_mem ?_ _)
    · rw [hLeadEval]; exact algebra_adjoin_le_adjoin AlgNumbers {x} (aeval_mem_adjoin_singleton AlgNumbers x)
    · rw [hTEq]; exact inv_mem (sub_mem (mem_adjoin_simple_self AlgNumbers x)
          (IntermediateField.natCast_mem _ e))
  have hEvalZero : MvPolynomial.eval₂ (fieldMap.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ = 0 := by
    have h : MvPolynomial.aeval ![x, y] F = MvPolynomial.eval₂
        (fieldMap.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
      rw [MvPolynomial.aeval_def, hFDef, MvPolynomial.eval₂_map]; rfl
    rw [← h, hAevalZero]
  have hEvalG : evalBivariate fieldMap C.t (a * y) g = 0 := by
    rw [value_shifted_monic fieldMap G₀ hTotalDegLe hDegPos e x y C.t htx, hEvalZero, mul_zero]
  have hadj : AlgNumbers⟮C.t, a * y⟯ = ⊤ := by
    have h := adjoin_shift_inv_mul_eq_top x y a (e : AlgNumbers) hgen ha0 hax
    rwa [← hkSqMul] at h
  have hAevalInj : Function.Injective (aeval C.t : AlgNumbers[X] →ₐ[AlgNumbers] Ω) :=
      transcendental_iff_injective.mp C.transcendental
  have hcomp : (aeval C.t).toRingHom.comp (mapRingHom f) =
      eval₂RingHom (fieldMap.comp (algebraMap (𝓞 K) K)) C.t := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hMapDef5, hφ]
  have hp0 : (g.map (mapRingHom f)).eval₂ (aeval C.t).toRingHom (a * y) = 0 := by
    rw [eval₂_map, hcomp]; exact hEvalG
  have hpdeg : (g.map (mapRingHom f)).natDegree = C.coveringDegree := by
    rw [natDegree_map_eq_of_injective hfK, hgDeg, hTangent, hDegEq]
  have hCurve := separable_of_generator_full_degree C (g.map (mapRingHom f)) (hgMonic.map _) (a * y) hp0 hpdeg hadj
  rw [Polynomial.map_map] at hCurve
  obtain ⟨lambda, hGrowthBound3, h1, h2, h3⟩ := iterated_height_bounds_le_ninth_power_mul δ hδ1 L hL
  obtain ⟨B, Δ, hBezout, hΔ, hDerivation, hDeltaBounds⟩ := exists_bounded_derivative_bezout g δ
      (((δ : ℝ) + 2) ^ 3 * (L + 1)) lambda hgMonic
    (by rw [hgDeg]; exact hDegPos) (by rw [hgDeg]; exact hDegLe) hw hsize
    ⟨Ω, inferInstance, (aeval C.t).toRingHom.comp (mapRingHom f), hAevalInj.comp hfK, hCurve⟩
  obtain ⟨R, hRBound, hFiltration, hRSpec⟩ := exists_bounded_separable_power_cover Δ (2 * δ ^ 3) _ hGrowthBound3 hΔ hDeltaBounds
  have hDeltaLe : δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hδδ' : δ * δ ≤ 2 * δ ^ 3 := by nlinarith [Nat.le_self_pow (by norm_num : 3 ≠ 0) δ]
  have hApproxBound : HasBivariateSizeBound g (2 * δ ^ 3) (5 * ((δ : ℝ) + 2) ^ 9 * (L + 1)) := by
    refine ⟨by rw [hgDeg]; omega, fun k => ⟨?_, fun j => (hsize k j).trans h1⟩⟩
    calc (g.coeff k).natDegree ≤ δ * (g.natDegree - k) := hw k
      _ ≤ δ * δ := Nat.mul_le_mul_left _ (by rw [hgDeg]; omega)
      _ ≤ 2 * δ ^ 3 := hδδ'
  refine ⟨⟨g, B, Δ, R, hgMonic, by rw [hgDeg]; exact hDegLe, hw, hBezout, hΔ, hRBound, hFiltration,
    ⟨hApproxBound, bivariate_size_bound_mono_height hDerivation h2, bivariate_size_bound_mono_height hDeltaBounds h2, bivariate_size_bound_mono_height hRSpec h3⟩⟩,
    Ω, inferInstance, inferInstance, C, a * y, gg, ⟨hEvalG, hadj, hTangent.trans (hDegEq.trans hgDeg.symm)⟩,
        ?_, hg2, hGenus, ?_⟩
  ·
    intro v hv2
    have hv' : v.1 (x - algebraMap AlgNumbers Ω e) < 1 := by
      rw [hkSqMul, map_inv₀] at hv2; exact (one_lt_inv_iff₀.mp hv2).2
    have hLeadNe2 : (toIteratedPolynomial F).leadingCoeff.eval (e : AlgNumbers) ≠ 0 := by
      rw [hFDef, nested_polynomial_map, leadingCoeff_map_of_injective hfK, coe_mapRingHom, eval_natCast_map]
      exact (map_ne_zero_iff f hf).mpr hlead
    have hSeparable : ((toIteratedPolynomial F).map (evalRingHom (e : AlgNumbers))).Separable := by
      have h := hsep.map (f := i)
      rw [Polynomial.map_map, Polynomial.map_map] at h
      rw [hFDef, nested_polynomial_map, Polynomial.map_map]
      convert h using 2
      refine Polynomial.ringHom_ext (fun r => ?_) ?_ <;> simp [hMapDef5]
    have h := valuation_shift_of_separable_fiber F x y (e : AlgNumbers) hgen hAevalZero hLeadNe2 hSeparable v hv'
    rw [hkSqMul, map_inv₀, h, ← WithZero.exp_neg, neg_neg]
  ·
    intro P hP j
    have hBound := ht_coordinate_le_of_nonzero_fiber G δ H hδ hH P hP (specialization_ne_zero_of_large_height hG' (P 0)) j
    by_cases hPe : P 0 = (e : K)
    · left
      have h0 : StatementData.ht (P 0) ≤ 2 * δ + 2 := by
        have h := ht_natCast_add_inv_le e (0 : K)
        rw [inv_zero, add_zero, ht_zero, zero_add] at h
        rw [hPe]; linarith [log_shift_add_log_two_le e δ he]
      exact hBound.trans (absorb_shift_cost_into_sixth_power δ (by linarith) h0)
    · right
      have hsub : P 0 - (e : K) ≠ 0 := sub_ne_zero.mpr hPe
      refine ⟨(P 0 - e)⁻¹, (toIteratedPolynomial G₀).leadingCoeff.eval₂
          ((RingHom.id K).comp (algebraMap (𝓞 K) K)) (P 0) *
        (P 0 - e)⁻¹ ^ δ * P 1, ?_, ?_⟩
      · have hP' : ![P 0, P 1] = P := by ext k; fin_cases k <;> rfl
        have hEvalZero2 : MvPolynomial.eval₂ ((RingHom.id K).comp (algebraMap (𝓞 K) K)) ![P 0, P 1]
            G₀ = 0 := by
          rw [hP', RingHom.id_comp, ← MvPolynomial.eval_map, hG₀, MvPolynomial.smul_eval, hP,
              mul_zero]
        show evalBivariate (RingHom.id K) _ _ g = 0
        rw [value_shifted_monic (RingHom.id K)        G₀ hTotalDegLe hDegPos e (P 0) (P 1) _ (mul_inv_cancel₀ hsub),
            hEvalZero2, mul_zero]
      · have hP0 : P 0 = (e : K) + ((P 0 - e)⁻¹)⁻¹ := by rw [inv_inv]; ring
        have h0 : StatementData.ht (P 0) ≤ StatementData.ht (P 0 - e)⁻¹ + (2 * δ + 2) := by
          have h := ht_natCast_add_inv_le e (P 0 - e)⁻¹
          rw [← hP0] at h; linarith [log_shift_add_log_two_le e δ he]
        have hA : 1 ≤ H + 1 + StatementData.ht (P 0 - e)⁻¹ := by linarith [ht_nonneg (P 0 - e)⁻¹]
        calc StatementData.ht (P j) ≤ ((δ : ℝ) + 2) ^ 4 * (H + 1 + StatementData.ht (P 0)) := hBound
          _ ≤ ((δ : ℝ) + 2) ^ 4 * ((H + 1 + StatementData.ht (P 0 - e)⁻¹) + (2 * δ + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ ≤ _ := absorb_shift_cost_into_sixth_power δ hA le_rfl

end ArithBounds.FunctionFieldReduction
