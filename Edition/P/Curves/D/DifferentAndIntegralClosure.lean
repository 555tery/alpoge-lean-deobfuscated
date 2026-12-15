/- Reading edition
Relates integral closures over a separating parameter to plane models, characterizing the
trace dual by the derivative of the minimal polynomial and producing local generators.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace gauge_estimate

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_integrally_closed_adjoin_transcendental {t : K} (ht : Transcendental k t) : IsIntegrallyClosed (Algebra.adjoin k {t}) := by
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) :=
    .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  infer_instance

theorem aeval_aeval_eq_eval_two3 (t x : K) (p : k[X][X]) :
    aevalAeval t x p = eval₂ (aeval t).toRingHom x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem adjoin_pair_eq_tower (t x : K) : Algebra.adjoin k {t, x} =
    (Algebra.adjoin (Algebra.adjoin k {t}) {x}).restrictScalars k := by
  rw [Set.insert_eq, Algebra.adjoin_union_eq_adjoin_adjoin]

theorem trace_mul_mem_iff_mul_derivative_mem {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    [Algebra.IsSeparable k⟮t⟯ K] {x : K} (hx : IsIntegral (Algebra.adjoin k {t}) x)
    (htop : Algebra.adjoin k⟮t⟯ {x} = ⊤) (y : K) :
    (∀ b ∈ Algebra.adjoin k {t, x}, (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
      y * aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) ∈ Algebra.adjoin k {t, x} := by
  have := is_integrally_closed_adjoin_transcendental ht
  have hd := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {t}) k⟮t⟯ htop hx
  have hD : aeval x (derivative (minpoly k⟮t⟯ x)) =
      aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hx, derivative_map,
      aeval_map_algebraMap]
  have hNonzero : aeval x (derivative (minpoly k⟮t⟯ x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮t⟯ x).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [hD] at hd hNonzero
  rw [adjoin_pair_eq_tower]
  have key : y ∈ (Algebra.traceForm k⟮t⟯ K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {t}) {x})) ↔ _ :=
    Iff.of_eq (congrArg (y ∈ ·) hd)
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists] at key
  simp only [Subalgebra.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ := key.1 fun b hb =>
      Submodule.mem_one.2 ⟨⟨_, h b hb⟩, Subtype.ext (by simp [Algebra.traceForm_apply])⟩
    rw [← e, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hNonzero]
    exact hb
  · intro h b hb
    obtain ⟨⟨a, ha⟩, e⟩ := Submodule.mem_one.1 (key.2 ⟨_, h, by
      rw [smul_eq_mul, mul_comm y, inv_mul_cancel_left₀ hNonzero]⟩ b hb)
    have : (Algebra.trace k⟮t⟯ K (y * b) : K) = a := by
      rw [← Algebra.traceForm_apply, ← e]; rfl
    exact this ▸ ha


theorem mem_closure_iff_is_integral3 {t f : K} : f ∈ integralClosureAdjoin k t ↔ IsIntegral (Algebra.adjoin k {t}) f := Iff.rfl

theorem self_mem_closure5 (t : K) : t ∈ integralClosureAdjoin k t :=
  mem_closure_iff_is_integral3.2 (isIntegral_algebraMap (x := (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ :
    Algebra.adjoin k {t})))

def bivariateMinpoly {t : K} (ht : Transcendental k t) (x : K) : k[X][X] :=
  (minpoly (Algebra.adjoin k {t}) x).map
    ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])

theorem aeval_comp_algEquiv_symm {t : K} (ht : Transcendental k t) :
    (aeval t).toRingHom.comp
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X]) =
      algebraMap (Algebra.adjoin k {t}) K := by
  ext a
  have h := congrArg Subtype.val ((Polynomial.algEquivOfTranscendental k t ht).apply_symm_apply a)
  rw [Polynomial.algEquivOfTranscendental_apply] at h
  rw [Polynomial.aeval_subalgebra_coe] at h
  exact h

theorem aevalAeval_map_minpoly {t : K} (ht : Transcendental k t) (x : K) (p : (Algebra.adjoin k {t})[X]) :
    aevalAeval t x (p.map
      ((Polynomial.algEquivOfTranscendental k t ht).symm : Algebra.adjoin k {t} →+* k[X])) =
      aeval x p := by
  rw [aeval_aeval_eq_eval_two3, eval₂_map, aeval_comp_algEquiv_symm, aeval_def]

theorem exists_local_plane_with_different (exists_universal_exponential : IntegralClosureChartProperties) (overHomOfComp : DedekindOverringProperties) (gen : LocalIntegralGenerator) (jac : LocalDifferentialDerivativeCriterion)
    [PerfectField k] (hK : IsOneVariableFunctionField k K) {t : K} [FiniteDimensional k⟮t⟯ K]
    (ht : IsSeparatingTranscendental k t)
    (W : ValuationSubring K) (hW : Over k W) (htMemW : t ∈ W) :
    ∃ x d u : K, u ∈ Algebra.adjoin k {t, x} ∧ W.valuation u = 1 ∧
      (∀ b ∈ integralClosureAdjoin k t, u * b ∈ Algebra.adjoin k {t, x}) ∧
      Algebra.adjoin k {t, x} ≤ integralClosureAdjoin k t ∧
      (∀ s : K, s • KaehlerDifferential.D k K t ∈ formsOn2 k (W : Set K) ↔ s * d ∈ W) ∧
      ∀ y : K, (∀ b ∈ Algebra.adjoin k {t, x},
        (Algebra.trace k⟮t⟯ K (y * b) : K) ∈ Algebra.adjoin k {t}) ↔
          y * d ∈ Algebra.adjoin k {t, x} := by
  have hUniversalExp := exists_universal_exponential k K hK t ht.1
  obtain ⟨hB, -, -⟩ := hUniversalExp.1
  have hsep := ht.2
  have hWMem : (integralClosureAdjoin k t : Set K) ⊆ W := (hUniversalExp.2.1 W hW).2 htMemW
  have hOverHom := overHomOfComp K (integralClosureAdjoin k t).toSubring hB.isDedekind hB.fraction
  obtain ⟨x, hxB, u, hu, hWitness, hUpperBound7⟩ := gen k K hK t W ht hW htMemW
  have hxi : IsIntegral (Algebra.adjoin k {t}) x := mem_closure_iff_is_integral3.1 hxB
  have hle : Algebra.adjoin k {t, x} ≤ integralClosureAdjoin k t := by
    rw [Algebra.adjoin_le_iff]
    rintro z (rfl | rfl)
    · exact self_mem_closure5 z
    · exact hxB
  have hAlgebraic15 : IsAlgebraic k⟮t⟯ x := (Algebra.IsIntegral.isIntegral x).isAlgebraic
  have hsub : ∀ z ∈ Algebra.adjoin k {t, x}, z ∈ k⟮t⟯⟮x⟯ := by
    intro z hz
    rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hAlgebraic15]
    have : Algebra.adjoin k {t, x} ≤ (Algebra.adjoin k⟮t⟯ {x}).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | rfl)
      · have := Subalgebra.algebraMap_mem (Algebra.adjoin k⟮z⟯ {x}) (AdjoinSimple.gen k z)
        rwa [AdjoinSimple.algebraMap_gen] at this
      · exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin (Set.mem_singleton _))
    exact this hz
  have hField : k⟮t⟯⟮x⟯ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have := hB.fraction
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := integralClosureAdjoin k t) y
    have hu0 : u ≠ 0 := by rintro rfl; simp at hWitness
    have e : (algebraMap (integralClosureAdjoin k t) K a) / (algebraMap (integralClosureAdjoin k t) K b) =
        (u * a) / (u * b) := by rw [mul_div_mul_left _ _ hu0]; rfl
    rw [e]
    exact div_mem (hsub _ (hUpperBound7 _ a.2)) (hsub _ (hUpperBound7 _ b.2))
  have htop : Algebra.adjoin k⟮t⟯ {x} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hAlgebraic15, hField, top_toSubalgebra]
  have := is_integrally_closed_adjoin_transcendental ht.1
  have hdeg : (bivariateMinpoly ht.1 x).natDegree = Module.finrank k⟮t⟯ K := by
    rw [bivariateMinpoly, (minpoly.monic hxi).natDegree_map, ← finrank_top', ← hField,
      adjoin.finrank (Algebra.IsIntegral.isIntegral x),
      minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hxi, (minpoly.monic hxi).natDegree_map]
  have hloc : ∀ y ∈ W, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      u * y ∈ Algebra.adjoin k {t, x} := by
    intro y hy
    obtain ⟨c, hB3, hcSpec, hCoeff3⟩ := (hOverHom.2.2 W hWMem).1 y hy
    refine ⟨u * (u * c), mul_mem hu (hUpperBound7 c hB3), by simp [hWitness, hcSpec], ?_⟩
    rw [show u * (u * c) * y = u * (u * (c * y)) by ring]
    exact mul_mem hu (hUpperBound7 _ hCoeff3)
  have hj := jac k K hK t x W (bivariateMinpoly ht.1 x) ht hW htMemW (hWMem hxB) ((minpoly.monic hxi).map _) hdeg
    (by rw [bivariateMinpoly, aevalAeval_map_minpoly, minpoly.aeval]) hloc
  refine ⟨x, aeval x (derivative (minpoly (Algebra.adjoin k {t}) x)), u, hu, hWitness, hUpperBound7, hle,
    fun s => ?_, trace_mul_mem_iff_mul_derivative_mem ht.1 hxi htop⟩
  rw [hj, bivariateMinpoly, derivative_map, aevalAeval_map_minpoly]

theorem ideal_eq_top_of_exists_valuation_eq_one (B : Subalgebra k K) [IsDedekindDomain B] [IsFractionRing B K]
    (hint : ∀ f : K, (∀ W : ValuationSubring K, (B : Set K) ⊆ W → f ∈ W) → f ∈ B) (I : Ideal B)
    (h : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ b ∈ I, W.valuation (b : K) = 1) :
    I = ⊤ := by
  by_contra hNonzero
  have hbot : I ≠ ⊥ := by
    obtain ⟨b, hb, hWitness⟩ := h ⊤ (fun _ _ => trivial)
    intro h0
    rw [h0, Ideal.mem_bot] at hb
    simp [hb] at hWitness
  have hIndexJ : ¬ ((I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ ≤ 1) := by
    intro hle
    have : (1 : FractionalIdeal (nonZeroDivisors B) K) ≤ I := by
      calc (1 : FractionalIdeal (nonZeroDivisors B) K)
          = I * (I : FractionalIdeal (nonZeroDivisors B) K)⁻¹ :=
            (FractionalIdeal.coe_ideal_mul_inv I hbot).symm
        _ ≤ I * 1 := by gcongr
        _ = I := mul_one _
    exact hNonzero (by
      rw [← Ideal.one_eq_top, ← FractionalIdeal.coeIdeal_eq_one (K := K)]
      exact le_antisymm FractionalIdeal.coeIdeal_le_one this)
  obtain ⟨f, hFRel, hf1⟩ := SetLike.not_le_iff_exists.1 hIndexJ
  have hfB : f ∉ B := fun hfB => hf1 ((FractionalIdeal.mem_one_iff _).2 ⟨⟨f, hfB⟩, rfl⟩)
  apply hfB
  apply hint
  intro W hW
  obtain ⟨b, hb, hWitness⟩ := h W hW
  have hfb : f * b ∈ (1 : FractionalIdeal (nonZeroDivisors B) K) :=
    (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.2 hbot)).1 hFRel _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, hb, rfl⟩)
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 hfb
  have hCoeff4 : f * b ∈ W := hc ▸ hW c.2
  rw [← ValuationSubring.valuation_le_one_iff] at hCoeff4 ⊢
  rwa [map_mul, hWitness, mul_one] at hCoeff4

theorem valuation_integrality_consequences : TraceDualBoundsOfMonicGenerator := by
  intro _ sep exists_universal_exponential overHomOfComp gen jac k K _ _ _ _ hK t s ht
  have hUniversalExp := exists_universal_exponential k K hK t ht.1
  obtain ⟨hB, -, -⟩ := hUniversalExp.1
  have := hB.isDedekind
  have := hB.fraction
  have : FiniteDimensional k⟮t⟯ K := (sep k K hK).1 t ht.1
  have hOverHom := overHomOfComp K (integralClosureAdjoin k t).toSubring hB.isDedekind hB.fraction
  have hWMem : ∀ W : ValuationSubring K, (integralClosureAdjoin k t : Set K) ⊆ W → Over k W ∧ t ∈ W :=
    fun W hW => ⟨fun c => hW (Subalgebra.algebraMap_mem _ c), hW (self_mem_closure5 t)⟩
  constructor
  · intro hs W hW htMemW
    obtain ⟨x, d, u, -, -, -, hle, hEvalEq6, hIdentity4⟩ := exists_local_plane_with_different exists_universal_exponential overHomOfComp gen jac hK ht W hW htMemW
    rw [hEvalEq6]
    exact (hUniversalExp.2.1 W hW).2 htMemW (hle ((hIdentity4 s).1 fun b hb => hs b (hle hb)))
  · intro h
    let I : Ideal (integralClosureAdjoin k t) :=
      { carrier := {b | ∀ f ∈ integralClosureAdjoin k t,
          (Algebra.trace k⟮t⟯ K (s * ((b : K) * f)) : K) ∈ Algebra.adjoin k {t}}
        add_mem' := fun {a b} ha hb f hf => by
          simp only [Subalgebra.coe_add, add_mul, mul_add, map_add,
            IntermediateField.coe_add]
          exact add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by simp
        smul_mem' := fun c b hb f hf => by
          have := hb _ (mul_mem c.2 hf)
          simp only [smul_eq_mul, Subalgebra.coe_mul]
          rwa [show (c : K) * b * f = b * (c * f) by ring] }
    have hI : I = ⊤ := by
      refine ideal_eq_top_of_exists_valuation_eq_one (integralClosureAdjoin k t) (fun f hf => hOverHom.1 _ le_rfl f hf) I fun W hW => ?_
      obtain ⟨hRadical, htMemW⟩ := hWMem W hW
      obtain ⟨x, d, u, hu, hWitness, hUpperBound7, hle, hEvalEq6, hIdentity4⟩ := exists_local_plane_with_different exists_universal_exponential overHomOfComp gen jac hK ht W hRadical htMemW
      obtain ⟨c, hB3, hcSpec, hc⟩ := (hOverHom.2.2 W hW).1 _ ((hEvalEq6 s).1 (h W hRadical htMemW))
      have h1 : u * c * s * d ∈ Algebra.adjoin k {t, x} := by
        rw [show u * c * s * d = u * (c * (s * d)) by ring]
        exact hUpperBound7 _ hc
      have h2 := (hIdentity4 (u * c * s)).2 h1
      refine ⟨⟨u * u * c, mul_mem (mul_mem (hle hu) (hle hu)) hB3⟩, fun f hf => ?_, ?_⟩
      · have := h2 _ (hUpperBound7 f hf)
        rwa [show u * c * s * (u * f) = s * (u * u * c * f) by ring] at this
      · simp [hWitness, hcSpec]
    intro f hf
    have h1 : (1 : integralClosureAdjoin k t) ∈ I := hI ▸ Submodule.mem_top
    simpa using h1 f hf

end gauge_estimate

theorem gauge_estimate : TraceDualBoundsOfMonicGenerator := gauge_estimate.valuation_integrality_consequences

end ArithmeticCore.SmoothCurveData
