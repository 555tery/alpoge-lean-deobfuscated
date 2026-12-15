/- Reading edition
Builds a hyperelliptic function field y² = a(x) with squarefree octic a over ℚ, checks
both affine charts, and shows three independent regular differentials x^i dx / y exist.
-/

import P.SurfaceInequalities.H.HyperellipticModelReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair

open SmoothCurveData AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace octic_hyperelliptic_model_exists

theorem aeval_mem_of_rat_mem {K : Type} [Field K] [Algebra ℚ K] (W : Subring K)
    (hW : ∀ c : ℚ, algebraMap ℚ K c ∈ W) {x : K} (hx : x ∈ W) (p : ℚ[X]) : aeval x p ∈ W := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact W.add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact W.mul_mem (hW c) (W.pow_mem hx n)

theorem mem_of_sq_mem {K : Type} [Field K] (W : ValuationSubring K) {y : K} (hy : y ^ 2 ∈ W) :
    y ∈ W := by
  rcases W.mem_or_inv_mem y with h | h
  · exact h
  · by_cases h0 : y = 0
    · rw [h0]; exact W.zero_mem
    · have : y = y ^ 2 * y⁻¹ := by field_simp
      rw [this]; exact W.mul_mem _ _ hy h

theorem reverse_square_relation {K : Type} [Field K] [Algebra ℚ K] (a : ℚ[X]) (ha : a.natDegree = 8) {x y : K}
    (hx : x ≠ 0) (hy2 : y ^ 2 = aeval x a) : (y / x ^ 4) ^ 2 = aeval x⁻¹ a.reverse := by
  have _i : Invertible x := invertibleOfNonzero hx
  have h := Polynomial.eval₂_reverse_mul_pow (algebraMap ℚ K) x a
  rw [invOf_eq_inv, ha] at h
  have hAuxBound : x ^ 8 ≠ 0 := pow_ne_zero _ hx
  rw [div_pow, ← pow_mul, aeval_def, div_eq_iff hAuxBound, hy2, aeval_def, ← h]


theorem is_algebraic_rat_map {A B : Type} [Field A] [Field B] {iA : Algebra ℚ A} {instB : Algebra ℚ B}
    (σ : A →+* B) {z : A} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (σ z) := by
  obtain ⟨p, hp, hz⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [aeval_def] at hz ⊢
  have := congrArg σ hz
  rwa [hom_eval₂, map_zero, RingHom.ext_rat (σ.comp (algebraMap ℚ A)) (algebraMap ℚ B)] at this

theorem isAlgebraic_of_map {A B : Type} [Field A] [Field B] {iA : Algebra ℚ A} {instB : Algebra ℚ B}
    (σ : A →+* B) (hσ : Function.Injective σ) {z : A} (h : IsAlgebraic ℚ (σ z)) :
    IsAlgebraic ℚ z := by
  obtain ⟨p, hp, hz⟩ := h
  refine ⟨p, hp, ?_⟩
  rw [aeval_def] at hz ⊢
  rw [← RingHom.ext_rat (σ.comp (algebraMap ℚ A)) (algebraMap ℚ B), ← hom_eval₂] at hz
  exact hσ (hz.trans (map_zero σ).symm)

theorem ratFunc_const_of_isAlgebraic {B : Type} [Field B] {instB : Algebra ℚ B} (σ : RatFunc ℚ →+* B)
    (hσ : Function.Injective σ) (l : RatFunc ℚ) (h : IsAlgebraic ℚ (σ l)) :
    ∃ q : ℚ, l = RatFunc.C q := by
  by_contra hl
  exact RatFunc.transcendental_of_ne_C l hl (isAlgebraic_of_map σ hσ h)

theorem differential_mem_forms_of_mem {K : Type} [Field K] [Algebra ℚ K] (a : ℚ[X]) (hsq : Squarefree a)
    {x y : K} (hy : y ≠ 0) (hy2 : y ^ 2 = aeval x a) (W : ValuationSubring K)
    (hW : ∀ c : ℚ, algebraMap ℚ K c ∈ W) (hx : x ∈ W) (i : ℕ) :
    (x ^ i / y) • D ℚ K x ∈ SmoothCurveData.formsOn2 ℚ (W : Set K) := by
  obtain ⟨u, v, huv⟩ := (PerfectField.separable_iff_squarefree.2 hsq : a.Separable)
  have hW' : ∀ c : ℚ, algebraMap ℚ K c ∈ W.toSubring := hW
  have hyAux8 : y ∈ W := mem_of_sq_mem W (hy2 ▸ aeval_mem_of_rat_mem W.toSubring hW' hx a)
  have hP : aeval x u ∈ W := aeval_mem_of_rat_mem W.toSubring hW' hx u
  have hQ : aeval x v ∈ W := aeval_mem_of_rat_mem W.toSubring hW' hx v
  have h1 : aeval x u * aeval x a + aeval x v * aeval x (derivative a) = 1 := by
    simpa using congrArg (aeval x) huv
  have hD : (aeval x (derivative a)) • D ℚ K x = (2 * y) • D ℚ K y := by
    rw [← Derivation.map_aeval, ← hy2, Derivation.leibniz_pow]
    simp [two_mul, add_smul, two_nsmul]
  have e1 : D ℚ K x = (aeval x u * y ^ 2) • D ℚ K x + (aeval x v * (2 * y)) • D ℚ K y := by
    calc D ℚ K x = (aeval x u * aeval x a + aeval x v * aeval x (derivative a)) • D ℚ K x := by
          rw [h1, one_smul]
      _ = (aeval x u * y ^ 2) • D ℚ K x + aeval x v • (aeval x (derivative a) • D ℚ K x) := by
          rw [add_smul, hy2, mul_smul, mul_smul]
      _ = _ := by rw [hD, smul_smul]
  have e2 : (x ^ i / y) • D ℚ K x =
      (x ^ i * aeval x u * y) • D ℚ K x + (2 * x ^ i * aeval x v) • D ℚ K y := by
    have c1 : x ^ i / y * (aeval x u * y ^ 2) = x ^ i * aeval x u * y := by
      rw [div_mul_eq_mul_div, div_eq_iff hy]; ring
    have c2 : x ^ i / y * (aeval x v * (2 * y)) = 2 * x ^ i * aeval x v := by
      rw [div_mul_eq_mul_div, div_eq_iff hy]; ring
    conv_lhs => rw [e1]
    rw [smul_add, smul_smul, smul_smul, c1, c2]
  rw [e2]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨_, ?_, x, hx, rfl⟩)
    (Submodule.subset_span ⟨_, ?_, y, hyAux8, rfl⟩)
  · exact W.mul_mem _ _ (W.mul_mem _ _ (W.pow_mem hx i) hP) hyAux8
  · exact W.mul_mem _ _ (W.mul_mem _ _ (by simp) (W.pow_mem hx i)) hQ

theorem valuation_eq_one_of_mem_of_inv_mem12 {K : Type} [Field K] (W : ValuationSubring K) {z : K} (hz : z ≠ 0)
    (h1 : z ∈ W) (h2 : z⁻¹ ∈ W) : W.valuation z = 1 := by
  have a1 := (W.valuation_le_one_iff z).2 h1
  have a2 := (W.valuation_le_one_iff _).2 h2
  refine le_antisymm a1 ?_
  by_contra h
  push Not at h
  have := mul_lt_one_of_lt_of_le h a2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one] at this
  exact lt_irrefl _ this

theorem differential_mem_forms_of_not_mem {K : Type} [Field K] [Algebra ℚ K] (a : ℚ[X]) (ha : a.natDegree = 8)
    {x y : K} (hx0 : x ≠ 0) (hy : y ≠ 0) (hy2 : y ^ 2 = aeval x a) (W : ValuationSubring K)
    (hW : ∀ c : ℚ, algebraMap ℚ K c ∈ W) (hx : x ∉ W) (i : ℕ) (hi : i ≤ 2) :
    (x ^ i / y) • D ℚ K x ∈ SmoothCurveData.formsOn2 ℚ (W : Set K) := by
  have hW' : ∀ c : ℚ, algebraMap ℚ K c ∈ W.toSubring := hW
  have ht : x⁻¹ ∈ W := (W.mem_or_inv_mem x).resolve_left hx
  set t := x⁻¹ with htDef
  set w := y / x ^ 4 with hwInv
  have hWeightAux4 : w ^ 2 = aeval t a.reverse := reverse_square_relation a ha hx0 hy2
  have hw0 : w ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
  have hwW : w ∈ W := mem_of_sq_mem W (hWeightAux4 ▸ aeval_mem_of_rat_mem W.toSubring hW' ht _)
  have htLower : W.valuation t < 1 := by
    refine lt_of_le_of_ne ((W.valuation_le_one_iff t).2 ht) fun h => hx ?_
    have : W.valuation t⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
    rwa [W.valuation_le_one_iff, htDef, inv_inv] at this
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := a.reverse)
  have hDecomp : aeval t a.reverse = algebraMap ℚ K a.leadingCoeff + t * aeval t q := by
    have := congrArg (aeval t) hq
    rw [coeff_zero_reverse] at this
    simp only [map_sub, aeval_C, map_mul, aeval_X] at this
    linear_combination this
  have hlc : a.leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]; rintro rfl; simp at ha
  have hv1 : W.valuation (algebraMap ℚ K a.leadingCoeff) = 1 :=
    valuation_eq_one_of_mem_of_inv_mem12 W ((map_ne_zero (algebraMap ℚ K)).2 hlc) (hW _)
      (by rw [← map_inv₀]; exact hW _)
  have hVSpec3 : W.valuation (t * aeval t q) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le htLower
      ((W.valuation_le_one_iff _).2 (aeval_mem_of_rat_mem W.toSubring hW' ht q))
  have hvw : W.valuation (w ^ 2) = 1 := by
    rw [hWeightAux4, hDecomp, Valuation.map_add_eq_of_lt_left _ (by rw [hv1]; exact hVSpec3), hv1]
  have hInvSqMem2 : (w ^ 2)⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, hvw, inv_one]
  have hc : -(t ^ (2 - i) * (w * (w ^ 2)⁻¹)) ∈ W :=
    W.neg_mem _ (W.mul_mem _ _ (W.pow_mem ht _) (W.mul_mem _ _ hwW hInvSqMem2))
  have hCoeff2 : D ℚ K x = (-(x ^ 2)) • D ℚ K t := by
    rw [htDef, Derivation.leibniz_inv, smul_smul]
    field_simp
    simp
  have hCoeffBound : x ^ i / y * -(x ^ 2) = -(t ^ (2 - i) * (w * (w ^ 2)⁻¹)) := by
    have hww : w * (w ^ 2)⁻¹ = x ^ 4 / y := by
      rw [hwInv]; field_simp
    rw [hww, htDef]
    interval_cases i <;> simp only [inv_pow] <;> field_simp <;> ring_nf
  rw [hCoeff2, smul_smul, hCoeffBound]
  exact Submodule.subset_span ⟨_, hc, t, ht, rfl⟩

theorem octic_presentations_and_regular_differentials (hB : CurveArithmeticPrerequisites) {K : Type} [Field K] [Algebra ℚ K] (a : ℚ[X]) (hsq : Squarefree a)
    (ha : a.natDegree = 8) (x y : K) (hT : Transcendental ℚ x) (hA : adjoin ℚ {x, y} = ⊤)
    (hy2 : y ^ 2 = aeval x a) (hN : y ∉ ℚ⟮x⟯)
    (hC : ∀ z : K, IsAlgebraic ℚ z → ∃ c : ℚ, algebraMap ℚ K c = z) :
    HyperellipticPresentation x y a ∧ HyperellipticPresentation x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionField2 ℚ K ∧
      LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
        ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ regularFormsAtAllValuationRings ℚ K := by
  have hx0 : x ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  have hy0 : y ≠ 0 := fun h => hN (h ▸ zero_mem _)
  have hmem : aeval x a ∈ ℚ⟮x⟯ :=
    IntermediateField.algebra_adjoin_le_adjoin ℚ {x} (aeval_mem_adjoin_singleton ℚ x)
  have hint : IsIntegral ℚ⟮x⟯ y := by
    refine ⟨Polynomial.X ^ 2 - C ⟨aeval x a, hmem⟩, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [hy2]
  have hfin : FiniteDimensional ℚ⟮x⟯ K := by
    have h1 := IntermediateField.adjoin.finiteDimensional hint
    have htop : IntermediateField.adjoin ℚ⟮x⟯ {y} = ⊤ := by
      have hr := IntermediateField.adjoin_simple_adjoin_simple ℚ x y
      rw [hA] at hr
      rw [eq_top_iff]
      intro z _
      have hz := hr ▸ IntermediateField.mem_top (x := z)
      exact hz
    rw [htop] at h1
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have hExt2 : IsOneVariableFunctionField ℚ K := ⟨x, hT, hfin⟩
  have hsep : IsSeparatingTranscendental ℚ x := ⟨hT, inferInstance⟩
  have hbij := (hB.hExtension12 ℚ K hExt2).2.2 x hsep
  refine ⟨⟨hT, hA, hy2, hN⟩,
    ⟨fun h => hT (IsAlgebraic.inv_iff.1 h), ?_, reverse_square_relation a ha hx0 hy2, ?_⟩,
    ⟨hExt2, hC⟩, ?_, ?_⟩
  · set S := IntermediateField.adjoin ℚ {x⁻¹, y / x ^ 4}
    have h1 : x⁻¹ ∈ S := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have h2 : y / x ^ 4 ∈ S := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
    have h3 : x ∈ S := by simpa using S.inv_mem h1
    have hyx : y = y / x ^ 4 * x ^ 4 := by field_simp
    have h4 : y ∈ S := by
      rw [hyx]; exact S.mul_mem h2 (pow_mem h3 4)
    rw [eq_top_iff, ← hA, IntermediateField.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact h3
    · exact h4
  · intro h
    apply hN
    have hxm := IntermediateField.mem_adjoin_simple_self ℚ x
    have hle : ℚ⟮x⁻¹⟯ ≤ ℚ⟮x⟯ := IntermediateField.adjoin_simple_le_iff.2 (inv_mem hxm)
    have hyx : y = y / x ^ 4 * x ^ 4 := by field_simp
    rw [hyx]
    exact (ℚ⟮x⟯).mul_mem (hle h) (pow_mem hxm 4)
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hs : (∑ i : Fin 3, algebraMap ℚ K (g i) * x ^ i.1 / y) • D ℚ K x = 0 := by
      rw [Finset.sum_smul, ← hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_div_assoc, mul_smul, algebraMap_smul]
    have h0 := hbij.1 (hs.trans (zero_smul K _).symm)
    rw [← Finset.sum_div, div_eq_zero_iff] at h0
    have hsum : ∑ i : Fin 3, algebraMap ℚ K (g i) * x ^ i.1 = 0 := h0.resolve_right hy0
    set P : ℚ[X] := ∑ i : Fin 3, C (g i) * Polynomial.X ^ i.1
    have hP : P = 0 := by
      by_contra hP
      refine hT ⟨P, hP, ?_⟩
      simpa [P, map_sum] using hsum
    intro i
    have := congrArg (fun p : ℚ[X] => p.coeff i.1) hP
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  · intro i
    rw [regularFormsAtAllValuationRings, Submodule.mem_iInf]
    intro W
    rw [Submodule.mem_iInf]
    intro hW
    by_cases hx : x ∈ W
    · exact differential_mem_forms_of_mem a hsq hy0 hy2 W hW hx i.1
    · exact differential_mem_forms_of_not_mem a ha hx0 hy0 hy2 W hW hx i.1 (Nat.lt_succ_iff.1 i.2)

theorem sq_ne_map_const_mul_squarefree (s : ℚ[X]) (hs : Squarefree s) (hd : 0 < s.natDegree) (c : ℚ) (hc : c ≠ 0)
    (r : RatFunc ℚ) : r ^ 2 ≠ algebraMap ℚ[X] (RatFunc ℚ) (C c * s) := by
  intro hr
  have hint : IsIntegral ℚ[X] r :=
    ⟨Polynomial.X ^ 2 - C (C c * s), monic_X_pow_sub_C _ two_ne_zero, by simp [hr]⟩
  obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← map_pow] at hr
  have hp := IsFractionRing.injective ℚ[X] (RatFunc ℚ) hr
  have homogeneous_eq_span_variable_pow : s = C c⁻¹ * p ^ 2 := by
    rw [hp, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  have hu : IsUnit p := hs p ⟨C c⁻¹, by rw [homogeneous_eq_span_variable_pow, sq, mul_comm]⟩
  have hsu : IsUnit s := by
    rw [homogeneous_eq_span_variable_pow]; exact (isUnit_C.2 (inv_ne_zero hc).isUnit).mul (hu.pow 2)
  have := natDegree_eq_zero_of_isUnit hsu
  omega

noncomputable def quadraticPolynomial (a : ℚ[X]) : (RatFunc ℚ)[X] :=
  Polynomial.X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) a)

theorem doubleCoverPoly_irreducible (a : ℚ[X]) (hsq : Squarefree a) (hd : 0 < a.natDegree) :
    Irreducible (quadraticPolynomial a) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr => ?_
  · rw [quadraticPolynomial, natDegree_X_pow_sub_C]; simp
  · refine sq_ne_map_const_mul_squarefree a hsq hd 1 one_ne_zero r ?_
    rw [quadraticPolynomial, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    simpa using hr

theorem exists_octic_function_field (hB : CurveArithmeticPrerequisites) (a : ℚ[X]) (hsq : Squarefree a) (ha : a.natDegree = 8) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K), HyperellipticPresentation x y a ∧
      HyperellipticPresentation x⁻¹ (y / x ^ 4) a.reverse ∧ IsFunctionField2 ℚ K ∧
        LinearIndependent ℚ (fun i : Fin 3 => (x ^ i.1 / y) • D ℚ K x) ∧
          ∀ i : Fin 3, (x ^ i.1 / y) • D ℚ K x ∈ regularFormsAtAllValuationRings ℚ K := by
  have hd : 0 < a.natDegree := by omega
  have : Fact (Irreducible (quadraticPolynomial a)) := ⟨doubleCoverPoly_irreducible a hsq hd⟩
  have hMon : (quadraticPolynomial a).Monic := monic_X_pow_sub_C _ two_ne_zero
  set c : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) a with hcDef
  set x : AdjoinRoot (quadraticPolynomial a) := algebraMap (RatFunc ℚ) _ RatFunc.X with hxDef3
  set y : AdjoinRoot (quadraticPolynomial a) := AdjoinRoot.root (quadraticPolynomial a) with hyDef
  have hPolyBound4 : ∀ p : ℚ[X], algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a))
      (algebraMap ℚ[X] (RatFunc ℚ) p) = aeval x p := by
    intro p
    have hx : x = ((IsScalarTower.toAlgHom ℚ (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a))).comp
        (IsScalarTower.toAlgHom ℚ ℚ[X] (RatFunc ℚ))) Polynomial.X := by
      simp [hxDef3, RatFunc.algebraMap_X]
    rw [hx, aeval_algHom_apply, aeval_X_left_apply]
    rfl
  have hyc : y ^ 2 = algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) c := by
    have := AdjoinRoot.eval₂_root (quadraticPolynomial a)
    rw [quadraticPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] at this
    exact this
  have hy2 : y ^ 2 = aeval x a := by rw [hyc, hcDef, hPolyBound4]
  have hinj := (algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a))).injective
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hc0 : c ≠ 0 := by
    rw [hcDef, Ne, map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))]; exact ha0
  have hq : ∀ q : ℚ, algebraMap ℚ (AdjoinRoot (quadraticPolynomial a)) q =
      algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) (RatFunc.C q) := by
    intro q; rw [← RatFunc.algebraMap_C, hPolyBound4, aeval_C]
  have hT : Transcendental ℚ x := by
    rintro ⟨p, hp, hpx⟩
    rw [← hPolyBound4, ← map_zero (algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)))] at hpx
    exact hp (IsFractionRing.injective ℚ[X] (RatFunc ℚ) ((hinj hpx).trans (map_zero _).symm))
  have hN : y ∉ ℚ⟮x⟯ := by
    intro h
    let R : IntermediateField ℚ (AdjoinRoot (quadraticPolynomial a)) :=
      Subfield.toIntermediateField (algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a))).fieldRange
        fun q => ⟨RatFunc.C q, (hq q).symm⟩
    have hle : ℚ⟮x⟯ ≤ R := IntermediateField.adjoin_simple_le_iff.2 ⟨RatFunc.X, rfl⟩
    obtain ⟨l, hl⟩ := hle h
    have hLogTwo3 : l ^ 2 = c := hinj (by rw [map_pow, hl, hyc])
    exact sq_ne_map_const_mul_squarefree a hsq hd 1 one_ne_zero l (by simpa using hLogTwo3)
  have hA : IntermediateField.adjoin ℚ {x, y} = ⊤ := by
    set S := IntermediateField.adjoin ℚ {x, y}
    have hxS : x ∈ S := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hyS : y ∈ S := IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
    have hpS : ∀ p : ℚ[X], aeval x p ∈ S := fun p =>
      aeval_mem_of_rat_mem S.toSubalgebra.toSubring (fun q => S.algebraMap_mem q) hxS p
    have hL : ∀ l : RatFunc ℚ, algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) l ∈ S := by
      intro l
      refine RatFunc.induction_on
        (P := fun l => algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) l ∈ S) l
        fun p q _ => ?_
      rw [map_div₀, hPolyBound4, hPolyBound4]
      exact S.div_mem (hpS p) (hpS q)
    rw [eq_top_iff]
    intro z _
    refine AdjoinRoot.induction_on (quadraticPolynomial a) z fun g => ?_
    rw [← AdjoinRoot.aeval_eq]
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n l => rw [aeval_monomial]; exact S.mul_mem (hL l) (pow_mem hyS n)
  refine ⟨AdjoinRoot (quadraticPolynomial a), inferInstance, inferInstance, x, y,
    octic_presentations_and_regular_differentials hB a hsq ha x y hT hA hy2 hN ?_⟩
  intro z hz
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  set r := g %ₘ (quadraticPolynomial a)
  have hMulLe := modByMonic_add_div g (quadraticPolynomial a)
  have hgr : AdjoinRoot.mk (quadraticPolynomial a) g = AdjoinRoot.mk (quadraticPolynomial a) r :=
    AdjoinRoot.mk_eq_mk.2 ⟨g /ₘ (quadraticPolynomial a), by linear_combination (-1 : (RatFunc ℚ)[X]) * hMulLe⟩
  have hNatDegLe : r.natDegree ≤ 1 := by
    by_cases hr0 : r = 0
    · rw [hr0]; simp
    · have := natDegree_lt_natDegree hr0 (degree_modByMonic_lt g hMon)
      have h2 : (quadraticPolynomial a).natDegree = 2 := by unfold quadraticPolynomial; exact natDegree_X_pow_sub_C
      omega
  set hEstimate14 := algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) (r.coeff 0)
  set e := algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) (r.coeff 1) * y
  have hz' : AdjoinRoot.mk (quadraticPolynomial a) g = e + hEstimate14 := by
    rw [hgr, ← AdjoinRoot.aeval_eq, eq_X_add_C_of_natDegree_le_one hNatDegLe]
    simp [e, hEstimate14, hyDef]
  have hSigma : eval₂ (AdjoinRoot.of (quadraticPolynomial a)) (-y) (quadraticPolynomial a) = 0 := by
    show eval₂ _ _ (Polynomial.X ^ 2 - C (algebraMap ℚ[X] (RatFunc ℚ) a)) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, ← AdjoinRoot.algebraMap_eq, hyc, sub_self]
  set σ := AdjoinRoot.lift (AdjoinRoot.of (quadraticPolynomial a)) (-y) hSigma
  have hSigmaAux8 : ∀ l, σ (algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) l) =
      algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) l := by
    intro l; rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hSigmaY : σ y = -y := AdjoinRoot.lift_root hSigma
  have hScale17 : σ (e + hEstimate14) = -e + hEstimate14 := by
    simp only [e, hEstimate14, map_add, map_mul, hSigmaAux8, hSigmaY]; ring
  rw [hz'] at hz ⊢
  have hz2 : IsAlgebraic ℚ (-e + hEstimate14) := hScale17 ▸ is_algebraic_rat_map σ hz
  have : CharZero (AdjoinRoot (quadraticPolynomial a)) := algebraRat.charZero _
  have h2 : (2 : AdjoinRoot (quadraticPolynomial a)) ≠ 0 := two_ne_zero
  have hHalf2 : IsAlgebraic ℚ ((2 : AdjoinRoot (quadraticPolynomial a))⁻¹) := by
    have := isAlgebraic_algebraMap (R := ℚ) (A := AdjoinRoot (quadraticPolynomial a)) ((2 : ℚ)⁻¹)
    simpa using this
  have hNonneg : IsAlgebraic ℚ hEstimate14 := by
    have := hHalf2.mul (hz.add hz2)
    have e1 : (2 : AdjoinRoot (quadraticPolynomial a))⁻¹ * (e + hEstimate14 + (-e + hEstimate14)) = hEstimate14 := by field_simp; ring
    rwa [e1] at this
  have he : IsAlgebraic ℚ e := by
    have := hHalf2.mul (hz.sub hz2)
    have e1 : (2 : AdjoinRoot (quadraticPolynomial a))⁻¹ * (e + hEstimate14 - (-e + hEstimate14)) = e := by field_simp; ring
    rwa [e1] at this
  obtain ⟨q0, hqPos2⟩ := ratFunc_const_of_isAlgebraic _ hinj _ hNonneg
  have hESq : e ^ 2 = algebraMap (RatFunc ℚ) (AdjoinRoot (quadraticPolynomial a)) (r.coeff 1 ^ 2 * c) := by
    simp only [e, mul_pow, hyc, map_mul, map_pow]
  obtain ⟨hFirstProduct, hqLower⟩ := ratFunc_const_of_isAlgebraic _ hinj _ (hESq ▸ he.pow 2)
  by_cases hCoeffZero39 : r.coeff 1 = 0
  · refine ⟨q0, ?_⟩
    rw [hq, ← hqPos2]
    simp [e, hEstimate14, hCoeffZero39]
  · exfalso
    have hQPowerBound : hFirstProduct ≠ 0 := by
      rintro rfl
      rw [map_zero] at hqLower
      exact mul_ne_zero (pow_ne_zero 2 hCoeffZero39) hc0 hqLower
    refine sq_ne_map_const_mul_squarefree a hsq hd hFirstProduct hQPowerBound (r.coeff 1 * c) ?_
    rw [map_mul, RatFunc.algebraMap_C, ← hqLower, ← hcDef]
    ring

end octic_hyperelliptic_model_exists

theorem octic_hyperelliptic_model_exists : OcticFunctionFieldReduction := by
  intro hB a hsq ha
  exact octic_hyperelliptic_model_exists.exists_octic_function_field hB a hsq ha

end ArithmeticCore.BogomolovMiyaokaYauTheory.EquivariantFiltrationPair
