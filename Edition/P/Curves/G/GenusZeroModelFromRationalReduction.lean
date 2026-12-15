/- Reading edition
Relates monic discriminants, divisibility over valuation rings and affine changes of
generator to unramified quotients, then assembles a genus zero model from rational
reduction data.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace genus_zero_model_of_rational_reduction

open Polynomial IntermediateField

theorem discr_map_of_monic2 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {h : R[X]} (hh : h.Monic) : (h.map φ).discr = φ h.discr := by
  by_cases h0 : h.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hh h0, Polynomial.map_one,
      show (1 : S[X]) = C 1 from C_1.symm, show (1 : R[X]) = C 1 from C_1.symm, discr_C,
      discr_C, map_one]
  · have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    have hdeg : (h.map φ).natDegree = h.natDegree := hh.natDegree_map φ
    have hPos4 : 0 < (h.map φ).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have e1 := resultant_deriv hpos
    have e2 := resultant_deriv hPos4
    rw [derivative_map, hdeg, resultant_map_map, e1, (hh.map φ).leadingCoeff,
      hh.leadingCoeff] at e2
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at e2
    have hu : IsUnit ((-1 : S) ^ (h.natDegree * (h.natDegree - 1) / 2)) :=
      isUnit_one.neg.pow _
    exact (hu.mul_left_cancel e2).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem monic_dvd_iff_map_dvd (O : ValuationSubring F) {h p : O[X]} (hh : h.Monic) :
    h ∣ p ↔ h.map (algebraMap O F) ∣ p.map (algebraMap O F) := by
  rw [← modByMonic_eq_zero_iff_dvd hh, ← modByMonic_eq_zero_iff_dvd (hh.map _),
    ← map_modByMonic _ hh, Polynomial.map_eq_zero_iff (IsFractionRing.injective O F)]

theorem unramified_quotient_iff_unit_discr (unramifiedCriterion : UnramifiedAdjoinRootIffUnitDiscr) (O : ValuationSubring F) (T : Set (ValuationSubring K))
    {y : K} (hy : Transcendental F y) {g : F[X]} (hg : g.Monic)
    (hT : ∀ p : F[X], g ∣ p ↔ ∀ P ∈ T, P.valuation (aeval y p) < 1) :
    HasFiniteUnramifiedQuotient (Algebra.adjoin O {y}) T ↔
      ∃ h : O[X], h.Monic ∧ h.map (algebraMap O F) = g ∧ IsUnit h.discr := by
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have hY5 : Transcendental O y := fun H => hy (H.extendScalars hinj)
  obtain ⟨e, he⟩ : ∃ e : O[X] ≃ₐ[O] Algebra.adjoin O {y},
      ∀ p : O[X], ((e p : Algebra.adjoin O {y}) : K) = aeval y (p.map (algebraMap O F)) :=
    ⟨algEquivOfTranscendental O y hY5, fun p => by
      rw [aeval_map_algebraMap, algEquivOfTranscendental_apply, aeval_subalgebra_coe]⟩
  have key : ∀ (J : Ideal (Algebra.adjoin O {y})),
      (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        ∀ p : O[X], e p ∈ J ↔ g ∣ p.map (algebraMap O F) := by
    intro J hIndexJ p
    rw [hIndexJ, hT, he]
  have quot : ∀ (h : O[X]) (J : Ideal (Algebra.adjoin O {y})), h.Monic →
      h.map (algebraMap O F) = g → (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        J = Ideal.map e (Ideal.span {h}) := by
    intro h J hh hMapEq63 hIndexJ
    have hc : Ideal.comap e J = Ideal.span {h} := by
      ext p
      rw [Ideal.mem_comap, key J hIndexJ, Ideal.mem_span_singleton, monic_dvd_iff_map_dvd O hh, hMapEq63]
    rw [← hc, Ideal.map_comap_of_surjective _ e.surjective]
  constructor
  · rintro ⟨J, hIndexJ, hfin, huAux⟩
    obtain ⟨q, hq, hqMem28⟩ : ∃ q : O[X], q.Monic ∧ e q ∈ J := by
      have hint := Algebra.IsIntegral.of_finite O (Algebra.adjoin O {y} ⧸ J)
      obtain ⟨q, hq, hqMem28⟩ :=
        hint.isIntegral (((Ideal.Quotient.mkₐ O J).comp (e : O[X] →ₐ[O] _)) Polynomial.X)
      refine ⟨q, hq, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, aeval_X_left_apply] at hqMem28
      exact Ideal.Quotient.eq_zero_iff_mem.mp hqMem28
    have hdvd : g ∣ q.map (algebraMap O F) := (key J hIndexJ q).mp hqMem28
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hdvd
    rw [hg.leadingCoeff, C_1, mul_one] at hh
    have hMonic73 : h.Monic := monic_of_injective hinj (hh ▸ hg)
    refine ⟨h, hMonic73, hh, ?_⟩
    have quotEquiv : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ J :=
      Ideal.quotientEquivAlg _ _ e (quot h J hMonic73 hh hIndexJ)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) :=
      Algebra.FormallyUnramified.of_equiv quotEquiv.symm
    exact (unramifiedCriterion O h hMonic73).mp this
  · rintro ⟨h, hMonic73, hMapEq63, hdisc⟩
    have hIndexJ : ∀ f, f ∈ Ideal.comap (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) ↔
        ∀ P ∈ T, P.valuation f.1 < 1 := by
      intro f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, monic_dvd_iff_map_dvd O hMonic73, hMapEq63, hT, ← he]
      simp
    have quotEquiv : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ Ideal.comap
        (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) :=
      Ideal.quotientEquivAlg _ _ e (quot h _ hMonic73 hMapEq63 hIndexJ)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) := (unramifiedCriterion O h hMonic73).mpr hdisc
    have : Module.Finite O (AdjoinRoot h) := hMonic73.finite_adjoinRoot
    exact ⟨_, hIndexJ, Module.Finite.equiv quotEquiv.toLinearEquiv, Algebra.FormallyUnramified.of_equiv quotEquiv⟩

theorem shift {T : Set (ValuationSubring K)} {u y : K} {a b c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (huy : u = algebraMap F K a * y + algebraMap F K b) {f : F[X]}
    (hT : ∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) :
    ∀ p : F[X], C c * f.comp (C a * Polynomial.X + C b) ∣ p ↔
      ∀ P ∈ T, P.valuation (aeval y p) < 1 := by
  have h1 : (C a * Polynomial.X + C b).comp (C a⁻¹ * (Polynomial.X - C b)) = Polynomial.X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have h2 : (C a⁻¹ * (Polynomial.X - C b)).comp (C a * Polynomial.X + C b) = Polynomial.X := by
    simp only [mul_comp, sub_comp, C_comp, X_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : F[X] ≃ₐ[F] F[X], ∀ q, σ q = q.comp (C a * Polynomial.X + C b) :=
    ⟨algEquivOfCompEqX _ _ h1 h2, fun q => by rw [algEquivOfCompEqX_apply, comp_eq_aeval]⟩
  have hy : aeval u (C a⁻¹ * (Polynomial.X - C b)) = y := by
    simp only [map_mul, map_sub, aeval_C, aeval_X, huy]
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  intro p
  have hp : p = σ (p.comp (C a⁻¹ * (Polynomial.X - C b))) := by
    rw [hσ, comp_assoc, h2, comp_X]
  rw [(isUnit_C.mpr (Ne.isUnit hc)).mul_left_dvd, ← hσ]
  conv_lhs => rw [hp]
  rw [map_dvd_iff, hT, aeval_comp, hy]

end genus_zero_model_of_rational_reduction

namespace genus_zero_model_of_rational_reduction

open Polynomial IntermediateField
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coeff_algebra_map_mul2 (r : F) (x : F⸨X⸩) (n : ℤ) :
    (algebraMap F F⸨X⸩ r * x).coeff n = r * x.coeff n := by
  rw [Genus2.algebraMap_eq_single_zero, HahnSeries.coeff_single_zero_mul]

theorem wittForm [NumberField F] (hB : CurveArithmeticPrerequisites) (poleUniqueness : GenusZeroGeneratorCriterion) {j : K →ₐ[F] F⸨X⸩}
    (hg : HasRiemannRochGenus F K 0) (ht : ∃ t, (j t).order = 1) {u y : K} (hu : F⟮u⟯ = ⊤)
    (huOrderNeg : (j u).order < 0) (hy : F⟮y⟯ = ⊤) (hyOrderNeg : (j y).order < 0) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * y + algebraMap F K b := by
  obtain ⟨hEvalNoneNeZero, hu1⟩ := ((poleUniqueness F K).2 j hg ht).2 u hu huOrderNeg
  obtain ⟨hyBound, hy1⟩ := ((poleUniqueness F K).2 j hg ht).2 y hy hyOrderNeg
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at huOrderNeg; exact lt_irrefl _ huOrderNeg
  have hy0 : j y ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at hyOrderNeg; exact lt_irrefl _ hyOrderNeg
  have hβ : (j u).coeff (-1) ≠ 0 := by simpa [hu1] using HahnSeries.coeff_order_eq_zero.not.mpr hu0
  have hα : (j y).coeff (-1) ≠ 0 := by simpa [hy1] using HahnSeries.coeff_order_eq_zero.not.mpr hy0
  obtain ⟨a, haDef⟩ : ∃ a, a = (j u).coeff (-1) / (j y).coeff (-1) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [haDef]; exact div_ne_zero hβ hα
  obtain ⟨z, hz⟩ : ∃ z, z = u - algebraMap F K a * y := ⟨_, rfl⟩
  have hzAux3 : j z = j u - algebraMap F F⸨X⸩ a * j y := by
    rw [hz, map_sub, map_mul, AlgHom.commutes]
  have hzEq : 0 ≤ (j z).order := by
    by_cases hjzZero : j z = 0
    · rw [hjzZero, HahnSeries.order_zero]
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ : ∃ n, (j z).order = n := ⟨_, rfl⟩
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr hjzZero
    rw [hn, hzAux3, HahnSeries.coeff_sub, coeff_algebra_map_mul2] at hc
    rw [hn] at hneg
    apply hc
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with hl | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu1]; exact hl),
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy1]; exact hl), mul_zero, sub_zero]
    · rw [he, haDef, div_mul_cancel₀ _ hα, sub_self]
  have imported_bound_spec : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → z ∈ W := by
    intro W hW
    by_cases hex : ∃ x ∈ W, (j x).order < 0
    · rw [hz]
      exact sub_mem (hEvalNoneNeZero W hW hex) (mul_mem (hW a) (hyBound W hW hex))
    · push Not at hex
      exact (hB.place_properties F K 0 j hg ht).2 W hW hex z hzEq
  have hExt2 : IsOneVariableFunctionField F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have halg : IsAlgebraic F z := ((hB.hLocalData9 F K hExt2).2.1 z).mp imported_bound_spec
  obtain ⟨b, hb⟩ : z ∈ (algebraMap F K).range := by
    by_contra hz'
    exact (hg.2 z hz').1 halg
  refine ⟨a, b, ha, ?_⟩
  rw [hb, hz]
  ring

theorem order_inv_mul_sub_const_neg {j : K →ₐ[F] F⸨X⸩} {u : K} (huOrderNeg : (j u).order < 0) (a b : F) (ha : a ≠ 0) :
    (j (algebraMap F K a⁻¹ * (u - algebraMap F K b))).order < 0 := by
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at huOrderNeg; exact lt_irrefl _ huOrderNeg
  refine lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero (g := (j u).order) ?_) huOrderNeg
  rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, coeff_algebra_map_mul2,
    HahnSeries.coeff_sub]
  have h0 : (algebraMap F F⸨X⸩ b).coeff (j u).order = 0 := by
    rw [Genus2.algebraMap_eq_single_zero, HahnSeries.coeff_single_of_ne huOrderNeg.ne]
  rw [h0, sub_zero]
  exact mul_ne_zero (inv_ne_zero ha) (HahnSeries.coeff_order_eq_zero.not.mpr hu0)

theorem is_unit_iff_valuation_eq_one [NumberField F] {w : NumberField.FinitePlace F} {O : ValuationSubring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : O) : IsUnit x ↔ w (x : F) = 1 := by
  have hmul : ∀ a b : F, w (a * b) = w a * w b := fun a b => by
    rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply,
      NumberField.FinitePlace.coe_apply, map_mul]
  have hBase4 : w (1 : F) = 1 := by rw [NumberField.FinitePlace.coe_apply, map_one]
  have hnn : ∀ a : F, 0 ≤ w a := fun a => by
    rw [NumberField.FinitePlace.coe_apply]; exact AbsoluteValue.nonneg _ _
  constructor
  · rintro ⟨v, rfl⟩
    have hm : ((v : O) : F) * ((v⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val v.mul_inv
    have h1 := (hO _).mp (v : O).2
    have h2 := (hO _).mp ((v⁻¹ : Oˣ) : O).2
    have h3 := hmul ((v : O) : F) ((v⁻¹ : Oˣ) : O)
    rw [hm, hBase4] at h3
    have := hnn ((v : O) : F)
    have := hnn (((v⁻¹ : Oˣ) : O) : F)
    exact le_antisymm h1 (by nlinarith)
  · intro hx
    have hNonzero : (x : F) ≠ 0 := by
      intro h0
      rw [h0, NumberField.FinitePlace.coe_apply, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : F)⁻¹ ∈ O := by
      rw [hO]
      have h3 := hmul (x : F) (x : F)⁻¹
      rw [mul_inv_cancel₀ hNonzero, hBase4, hx, one_mul] at h3
      rw [← h3]
    exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hNonzero]))

end genus_zero_model_of_rational_reduction

theorem genus_zero_model_of_rational_reduction : GenusZeroModelOfRationalReduction := by
  intro hB poleUniqueness unramifiedCriterion hLocAux F K _ _ _ _ g w O j hO hg ht hg0 T u f hu huOrderNeg hf hT
  subst hg0
  have hOrderNeg2 := hLocAux F K 0 w O j hO hg ht rfl
  have hStepError : ∀ y : K, (j y).order < 0 → Transcendental F y := by
    intro y hy haLe4
    have hmem : y ∈ (algebraMap F K).range := by
      by_contra hn
      exact (hg.2 y hn).1 haLe4
    obtain ⟨c, rfl⟩ := hmem
    rw [AlgHom.commutes, Genus2.algebraMap_eq_single_zero] at hy
    by_cases hc0 : c = 0
    · subst hc0
      simp at hy
    · rw [HahnSeries.order_single hc0] at hy
      exact lt_irrefl _ hy
  constructor
  · rintro ⟨V, φ, hfoc, het⟩
    obtain ⟨y, hy, hyOrderNeg, hFocEq⟩ := hOrderNeg2.2 V φ hfoc
    rw [hFocEq] at het
    obtain ⟨a, b, ha, huy⟩ := genus_zero_model_of_rational_reduction.wittForm hB poleUniqueness hg ht hu huOrderNeg hy hyOrderNeg
    have hc : ((a ^ f.natDegree)⁻¹ : F) ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
    have hgm : (Polynomial.C (a ^ f.natDegree)⁻¹ *
        f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear ha]; exact one_ne_zero),
        hf.leadingCoeff, Polynomial.leadingCoeff_linear ha, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ ha)]
    obtain ⟨h, hMonic73, hMapEq63, hdisc⟩ := (genus_zero_model_of_rational_reduction.unramified_quotient_iff_unit_discr unramifiedCriterion O T (hStepError y hyOrderNeg) hgm
      (genus_zero_model_of_rational_reduction.shift ha hc huy hT)).mp het
    refine ⟨a, b, (a ^ f.natDegree)⁻¹, _, ha, rfl, hgm, ?_, ?_⟩
    · intro i
      rw [← hMapEq63, Polynomial.coeff_map]
      exact (hO _).mp (h.coeff i).2
    · rw [← hMapEq63, genus_zero_model_of_rational_reduction.discr_map_of_monic2 _ hMonic73]
      exact (genus_zero_model_of_rational_reduction.is_unit_iff_valuation_eq_one hO h.discr).mp hdisc
  · rintro ⟨a, b, c, g, ha, rfl, hgm, hCoeffBound, hdisc⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hgm
    obtain ⟨y, hyDef⟩ : ∃ y, y = algebraMap F K a⁻¹ * (u - algebraMap F K b) := ⟨_, rfl⟩
    have huy : u = algebraMap F K a * y + algebraMap F K b := by
      rw [hyDef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hy : IntermediateField.adjoin F {y} = ⊤ := by
      rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huy]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.mem_adjoin_simple_self F y)) (IntermediateField.algebraMap_mem _ b)
    have hyOrderNeg : (j y).order < 0 := by
      rw [hyDef]
      exact genus_zero_model_of_rational_reduction.order_inv_mul_sub_const_neg huOrderNeg a b ha
    obtain ⟨V, φ, hφ, hfoc, hFocEq⟩ := hOrderNeg2.1 y hy hyOrderNeg
    refine ⟨V, φ, hfoc, ?_⟩
    rw [hφ, hFocEq]
    refine (genus_zero_model_of_rational_reduction.unramified_quotient_iff_unit_discr unramifiedCriterion O T (hStepError y hyOrderNeg) hgm
      (genus_zero_model_of_rational_reduction.shift ha hc huy hT)).mpr ?_
    have hlift : Polynomial.C c * f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈
        Polynomial.lifts (algebraMap O F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).mpr (hCoeffBound n)⟩, rfl⟩
    obtain ⟨h, hMapEq63, -, hMonic73⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    refine ⟨h, hMonic73, hMapEq63, ?_⟩
    rw [← hMapEq63, genus_zero_model_of_rational_reduction.discr_map_of_monic2 _ hMonic73] at hdisc
    exact (genus_zero_model_of_rational_reduction.is_unit_iff_valuation_eq_one hO h.discr).mpr hdisc

end ArithmeticCore.SmoothCurveData
