/- Reading edition
Combines extension degree and valuation estimates with polynomial relations of degree at
most M for three isogeny parameters to bound the torsion order by 16M⁹.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupBaseChange
import P.AdditionalResults.A.AdaptedValuationsAndPolynomialDegrees
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.L.LegendreValuationSubgroupBound
import P.AdditionalResults.L.LegendreSubgroupProductSumIdentity
import P.AdditionalResults.L.LegendreSubgroupProductArithmetic
import P.AdditionalResults.S.SubgroupCoordinateResultsAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section DegreeBound4

theorem natDegree_aeval_const_X_le (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem aeval_const_X_ne_zero (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have hEvalGEqAeval : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [hEvalGEqAeval, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem adjoin_gen_transcendental_rat {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem integral_and_finrank_le_totalDegree {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (hWitness : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have hHNeZero : H ≠ 0 := aeval_const_X_ne_zero G hG _ (adjoin_gen_transcendental_rat hl)
  have hAevalHZero : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← hWitness, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, hHNeZero, hAevalHZero⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hAevalHZero) hHNeZero).trans (natDegree_aeval_const_X_le G _)

end DegreeBound4

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valuation_base_ne_zero_eq_one (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem torsion_pointX_valuation_le (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (hNe19 : l ≠ 0)
    (hNeZero33 : l ≠ 1) (T : (legendreCurveAt l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hNsmul2 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (pointX2 T) ≤ max 1 (V.valuation l) := by
  have h := CyclicIsogenyBounds.C.torsion_x_valuation_bound E V.ValueGroup V.valuation l hNe19 hNeZero33 T n hn hNsmul2 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := valuation_base_ne_zero_eq_one V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem pointY_mem (V : ValuationSubring E) {l : E} (hlMem6 : l ∈ V) (T : (legendreCurveAt l).toAffine.Point)
    (hx : pointX2 T ∈ V) : CyclicIsogenyBounds.V.hInvLogMulLe T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [legendreCurveAt, legendreA2Coeff, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) hlMem6))
        (pow_mem hxV 2))) (mul_mem hlMem6 hxV)
    have hWitness := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at hWitness
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 hWitness)

end Int

section Main

theorem finite_map_addSubgroup {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem subgroup_polynomials_eq_of_params {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 routing_lower_bound : Ω} (h : l1 = routing_lower_bound)
    (hNe19 : routing_lower_bound ≠ 0) (hNeZero33 : routing_lower_bound ≠ 1) (C1 torsionSubgroup : AddSubgroup (legendreCurveAt l1).toAffine.Point) [Finite C1]
    (hTorsionLe : torsionSubgroup ≤ C1) (hMulLe17 : (legendreCurveAt routing_lower_bound).toAffine.Point) [Finite (AddSubgroup.zmultiples hMulLe17)]
    (torsionImage : AddSubgroup (legendreCurveAt routing_lower_bound).toAffine.Point) (hImageLe3 : torsionImage ≤ AddSubgroup.zmultiples hMulLe17)
    (hOrderEq10 : legendreSubgroupCard l1 C1 = legendreSubgroupCard routing_lower_bound (AddSubgroup.zmultiples hMulLe17))
    (hVectorEq : legendreFiveTuple l1 C1 = legendreFiveTuple routing_lower_bound (AddSubgroup.zmultiples hMulLe17))
    (hc : Nat.card torsionSubgroup = Nat.card torsionImage) :
    subgroupXProduct l1 C1 = subgroupXProduct routing_lower_bound (AddSubgroup.zmultiples hMulLe17) ∧ subgroupXProduct l1 torsionSubgroup = subgroupXProduct routing_lower_bound torsionImage := by
  subst h
  have hC := CyclicIsogenyBounds.V.subgroup_determined_by_data_proof Ω l1 hNe19 hNeZero33 C1 (AddSubgroup.zmultiples hMulLe17) hOrderEq10 hVectorEq
  subst hC
  exact ⟨rfl, by rw [eq_of_card_eq_in_finite_cyclic hMulLe17 torsionSubgroup torsionImage hTorsionLe hImageLe3 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem two_smul_zero_x_point {l : E} (hNe19 : l ≠ 0) : 2 • legendreAffineOrigin l hNe19 = 0 := by
  have hneg : -legendreAffineOrigin l hNe19 = legendreAffineOrigin l hNe19 := by
    rw [legendreAffineOrigin, Point.neg_some]
    congr 1
    simp [negY, legendreCurveAt]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem torsion_order_le_of_param_relations {l : E} (hl : Transcendental F l) (T : (legendreCurveAt l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (hNNonneg9 : 0 < N) (hTNeZero5 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, pointX2 T, CyclicIsogenyBounds.V.hInvLogMulLe T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, legendreFiveTuple l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have hNe19 := transcendental_ne_zero3 hl
  have hNeZero33 := transcendental_ne_one hl
  set C := AddSubgroup.zmultiples T with hCEq
  have hNSmulTZero : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hNNonneg9, hNSmulTZero⟩).finite_zmultiples
  have hCardEqN : legendreSubgroupCard l C = N := by rw [legendreSubgroupCard, Nat.card_zmultiples, hN]
  obtain ⟨G2, hGSquare, hSquareLe, hSquareVal⟩ := hG 2 (by decide)
  obtain ⟨gCube, hGCube, hCubeLe, hCubeVal⟩ := hG 3 (by decide)
  obtain ⟨gFourth, hGFourth, hFourthLe, hFourthVal⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := integral_and_finrank_le_totalDegree hl G2 hGSquare _ hSquareVal
  obtain ⟨-, hGammaMem3⟩ := integral_and_finrank_le_totalDegree hl gCube hGCube _ hCubeVal
  obtain ⟨-, hGammaMem4⟩ := integral_and_finrank_le_totalDegree hl gFourth hGFourth _ hFourthVal
  set compositumField : IntermediateField F⟮l⟯ E := F⟮l⟯⟮legendreFiveTuple l C 2⟯ ⊔ F⟮l⟯⟮legendreFiveTuple l C 3⟯ ⊔ F⟮l⟯⟮legendreFiveTuple l C 4⟯ with hFAux4
  have hδ : Module.finrank F⟮l⟯ compositumField ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans hSquareLe) (hGammaMem3.trans hCubeLe)) (hGammaMem4.trans hFourthLe)
      _ = M ^ 3 := by ring
  have hGenMem5 : l ∈ compositumField := by
    have := compositumField.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hCoeffMem13 : ∀ i, legendreFiveTuple l C i ∈ compositumField := by
    intro i
    fin_cases i
    · simpa [legendreFiveTuple] using hGenMem5
    · simp only [legendreFiveTuple, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) hGenMem5) (sub_mem hGenMem5 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮legendreFiveTuple l C 2⟯ ≤ compositumField) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮legendreFiveTuple l C 3⟯ ≤ compositumField) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮legendreFiveTuple l C 4⟯ ≤ compositumField) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → pointX2 T ∈ V := by
    intro V hF hlMem6
    have h := torsion_pointX_valuation_le V hF hNe19 hNeZero33 T N hNNonneg9 hNSmulTZero hTNeZero5
    rw [max_eq_left ((V.valuation_le_one_iff l).2 hlMem6)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (pointX2 T) := (isIntegral_of_mem_valuationSubrings2 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (CyclicIsogenyBounds.V.hInvLogMulLe T) :=
    (isIntegral_of_mem_valuationSubrings2 fun V hF hlMem6 => pointY_mem V hlMem6 T (hxV V hF hlMem6)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({pointX2 T, CyclicIsogenyBounds.V.hInvLogMulLe T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({pointX2 T, CyclicIsogenyBounds.V.hInvLogMulLe T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, hWlPos2, hw, hWPos⟩ := exists_adapted_valuation2 hl hfin
  obtain ⟨z, hz⟩ := exists_int_eq (w := w) hNe19
  have hZPos : 0 < z := by rw [hz] at hWPos; exact_mod_cast hWPos
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg hZPos.le]
  have hWlPos : 0 < wl := by omega
  obtain ⟨e, he0, signBit, π, hPiEq, hPiNeZero, hπ⟩ := valuation_bound_of_adapted hw hwl hWlPos compositumField
  have hdesc : ∀ C0 : AddSubgroup (legendreCurveAt l).toAffine.Point, C0 ≤ C →
      ∀ i, (subgroupXProduct l C).coeff i ∈ compositumField ∧ (subgroupXProduct l C0).coeff i ∈ compositumField := by
    intro C0 hProdNonneg23 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let adjoinField2 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      compositumField.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨pointMap, hInjective, hCData2⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) hProdNonneg23
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ adjoinField2.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ compositumField := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ adjoinField2 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup adjoinField2, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, hMapEq⟩ := (IntermediateField.mem_map compositumField).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using hMapEq)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ adjoinField2.fixingSubgroup →
        ((subgroupXProduct l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (subgroupXProduct l C).map ι ∧
        ((subgroupXProduct l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (subgroupXProduct l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ compositumField, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map compositumField).2 ⟨z, hz, rfl⟩)
      obtain ⟨pointMap2, hInjective2, hRangeSpec⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have hSigmaFixesIota : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l hGenMem5
      have hImageNe : ι l ≠ 0 := (map_ne_zero ι).2 hNe19
      have hImageNeOne : ι l ≠ 1 := fun h => hNeZero33 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map pointMap) := finite_map_addSubgroup C pointMap
      haveI : Finite ((C.map pointMap).map pointMap2) := finite_map_addSubgroup _ pointMap2
      haveI : Finite (C0.map pointMap) := finite_map_addSubgroup C0 pointMap
      haveI : Finite ((C0.map pointMap).map pointMap2) := finite_map_addSubgroup _ pointMap2
      have hSetRelation : C.map pointMap = AddSubgroup.zmultiples (pointMap T) := AddMonoidHom.map_zmultiples pointMap T
      haveI : Finite (AddSubgroup.zmultiples (pointMap T)) := hSetRelation ▸ finite_map_addSubgroup C pointMap
      have hOrderEq10 : legendreSubgroupCard ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map pointMap).map pointMap2) =
          legendreSubgroupCard (ι l) (AddSubgroup.zmultiples (pointMap T)) := by
        rw [secondJoint_map _ _ pointMap2 hInjective2, hSetRelation]
      have hVectorEq : legendreFiveTuple ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map pointMap).map pointMap2) =
          legendreFiveTuple (ι l) (AddSubgroup.zmultiples (pointMap T)) := by
        funext i
        rw [isogenyParameters_map _ _ pointMap2 hRangeSpec hInjective2, ← hSetRelation, isogenyParameters_map _ _ pointMap hCData2 hInjective]
        exact hfix _ (hCoeffMem13 i)
      have hcard : Nat.card ((C0.map pointMap).map pointMap2) = Nat.card (C0.map pointMap) :=
        AddSubgroup.card_map_of_injective hInjective2
      obtain ⟨h1, h2⟩ := subgroup_polynomials_eq_of_params hSigmaFixesIota hImageNe hImageNeOne ((C.map pointMap).map pointMap2) ((C0.map pointMap).map pointMap2)
        (AddSubgroup.map_mono (AddSubgroup.map_mono hProdNonneg23)) (pointMap T) (C0.map pointMap)
        (hSetRelation ▸ AddSubgroup.map_mono hProdNonneg23) hOrderEq10 hVectorEq hcard
      rw [← hSetRelation, subgroupPolynomial_map _ _ pointMap2 hRangeSpec hInjective2, subgroupPolynomial_map _ _ pointMap hCData2 hInjective] at h1
      rw [subgroupPolynomial_map _ _ pointMap2 hRangeSpec hInjective2, subgroupPolynomial_map _ _ pointMap hCData2 hInjective] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have hWTwoNVanish : w (2 * (legendreSubgroupCard l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hNNonneg9.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [hCardEqN]; exact this
  obtain ⟨C0, hProdNonneg23, hSubgroupProp, hNe⟩ := CyclicIsogenyBounds.C.valuative_certificate2 E w l hNe19 hNeZero33 C compositumField.toSubfield e wl hWTwoNVanish hwl
    hWlPos hGenMem5 (fun i => (hdesc ⊥ bot_le i).1) signBit
  have hCZeroLe : C0 ≤ C := fun T' hT' => ((hProdNonneg23 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) hCZeroLe
  set γ := CyclicIsogenyBounds.V.indicatorWeight l C0
  have hGammaMem : γ ∈ compositumField := CyclicIsogenyBounds.C.subgroup_product_mem_subfield E l hNe19 hNeZero33 C0 hSubgroupProp compositumField.toSubfield hGenMem5
    (fun i => (hdesc C0 hCZeroLe i).2)
  have hValEq7 : w γ = legendreSubgroupCard l C0 • w l := CyclicIsogenyBounds.C.subgroup_product_val_of_unit_x E w l hNe19 hNeZero33 C0
    (fun T' hT' => ((hProdNonneg23 T').1 hT'.1).2.resolve_left hT'.2)
  have hValCast2 : w γ = (((legendreSubgroupCard l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hValEq7, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have hGammaNeZero : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hValCast2; exact WithTop.top_ne_coe hValCast2
  have hGammaEq : γ = _ := CyclicIsogenyBounds.C.subgroup_product_eq_translated_sum E l hNe19 hNeZero33 C0 hSubgroupProp
  have hTorsionShift : ∀ T' ∈ nonzeroSubgroupPoints l C0, T' + legendreAffineOrigin l hNe19 ≠ 0 ∧ (2 * N) • (T' + legendreAffineOrigin l hNe19) = 0 := by
    intro T' hT'
    have hNSmulZero : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hCZeroLe hT'.1)
      rw [smul_comm, hNSmulTZero, smul_zero]
    refine ⟨fun h => hSubgroupProp ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, hNSmulZero, smul_zero, zero_add, mul_comm, ← smul_smul, two_smul_zero_x_point, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine isIntegral_of_mem_valuationSubrings2 fun V hF hlMem6 => ?_
    have hxs : ∀ T' ∈ nonzeroSubgroupPoints l C0, pointX2 (T' + legendreAffineOrigin l hNe19) ∈ V := by
      intro T' hT'
      have h := torsion_pointX_valuation_le V hF hNe19 hNeZero33 _ (2 * N) hN2 (hTorsionShift T' hT').2 (hTorsionShift T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 hlMem6)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [hGammaEq]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hlMem6) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have hAlphaMem13 : legendreA2Coeff l ∈ V := by simpa [legendreA2Coeff] using neg_mem (add_mem (one_mem V) hlMem6)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) hAlphaMem13) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine isIntegral_of_mem_valuationSubrings2 fun V hF hMemValuation => ?_
    have hValLeOne := (V.valuation_le_one_iff _).2 hMemValuation
    have hValMulInv : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hNe19, map_one]
    have hxs : ∀ T' ∈ nonzeroSubgroupPoints l C0, pointX2 (T' + legendreAffineOrigin l hNe19) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := torsion_pointX_valuation_le V hF hNe19 hNeZero33 _ (2 * N) hN2 (hTorsionShift T' hT').2 (hTorsionShift T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (pointX2 (T' + legendreAffineOrigin l hNe19)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', hValMulInv]
          · rw [max_eq_left h', one_mul]; exact hValLeOne
    have hAlphaMem13 : legendreA2Coeff l * l⁻¹ ∈ V := by
      have : legendreA2Coeff l * l⁻¹ = -(l⁻¹ + 1) := by rw [legendreA2Coeff]; field_simp
      rw [this]; exact neg_mem (add_mem hMemValuation (one_mem V))
    have hExpansion := finite_nonzeroSubgroupPoints l C0
    have e2 : l⁻¹ ^ 2 * γ = (legendreSubgroupCard l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ nonzeroSubgroupPoints l C0,
        (2 * (legendreA2Coeff l * l⁻¹) * (pointX2 (T' + legendreAffineOrigin l hNe19) * l⁻¹) + 3 * (pointX2 (T' + legendreAffineOrigin l hNe19) * l⁻¹) ^ 2) := by
      rw [hGammaEq, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hMemValuation) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) hAlphaMem13) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := grading_degree_le_of_relation hl hw hwl hWlPos γ hGammaNeZero hint hint' (legendreSubgroupCard l C0) hValCast2
  have hDegreeLe : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ compositumField := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := compositumField) ⟨γ, hGammaMem⟩
    rwa [IntermediateField.minpoly_eq] at this
  have hCombined := valuation_bound_in_finite_extension hw hwl hWlPos compositumField e he0 signBit π hPiEq hPiNeZero hπ
  set δ := Module.finrank F⟮l⟯ compositumField
  have hα' : legendreSubgroupCard l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = legendreSubgroupCard l C * e := by rw [hCardEqN]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound
