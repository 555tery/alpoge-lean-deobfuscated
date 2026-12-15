/- Reading edition
Establishes measurability of transcendental complex values and constructs local charts
describing function field embeddings through generators and their differential relations.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace complex_embedding_charts

open Polynomial IntermediateField

def generic2 {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem measurable_set_generic {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (generic2 σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (generic2 σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [generic2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, hNonzero⟩
      exact ⟨⟨p, hNonzero⟩, hp⟩
    · rintro ⟨⟨p, hNonzero⟩, hp⟩
      exact ⟨p, hp, hNonzero⟩
  rw [← compl_compl (generic2 σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem embedding_mem_generic {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : embeddingsOver K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ generic2 σ := by
  intro p hp
  by_contra hNonzero
  apply ht
  refine ⟨p, hNonzero, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem embedding_ext_of_two_generators {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (hAdjoinTop27 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : embeddingsOver K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (hAdjoinTop27 ▸ IntermediateField.mem_top)
  exact hx

theorem chart2 (hB : GoodReductionData) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : IsFunctionField2 F K) (σ : F →+* ℂ) {t y u s d dy ds : K} (ht : Transcendental F t)
    (hAdjoinTop27 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = dy • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = ds • KaehlerDifferential.D F K t)
    (χ₀ : embeddingsOver K σ) :
    ∃ (U V : Set ℂ) (yFun uFun fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn yFun U ∧ DifferentiableOn ℂ uFun U ∧ ContinuousOn fs U ∧ Set.InjOn uFun U ∧
      (∀ χ : embeddingsOver K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = yFun (χ.1 t) ∧
        χ.1 u = uFun (χ.1 t) ∧ χ.1 d = deriv uFun (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ generic2 σ → ∃ χ : embeddingsOver K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨hNeg, halfSupportIntegral, f1, hStepLe2, hV1, htLower, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y dy χ₀ ht hAdjoinTop27 hy
  obtain ⟨hSq2, hTransformEq, f2, hScaledSum4, hV2, hSq, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht hAdjoinTop27 hu
  obtain ⟨ScaledFormElimination, ChartMaximality, hCombined3, hJoint3, hV3, hCube2, hCubeBound3, hDerivEq9, h3, -⟩ := hB F K hK σ t y s ds χ₀ ht hAdjoinTop27 hs
  have hdNonneg : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ hSq hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (hScaledSum4.mem_nhds hSq)).hasStrictDerivAt
  obtain ⟨W, hWRange, hOpenW, hWAux2⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse hdNonneg)
  have hV : IsOpen (halfSupportIntegral ∩ hTransformEq ∩ ChartMaximality) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (hNeg ∩ f1 ⁻¹' (halfSupportIntegral ∩ hTransformEq ∩ ChartMaximality) ∩ hSq2 ∩ ScaledFormElimination ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage hStepLe2 hV).inter hScaledSum4).inter hJoint3).inter hOpenW
  have hFixedEq : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ htLower hy1).1.symm
  refine ⟨hNeg ∩ f1 ⁻¹' (halfSupportIntegral ∩ hTransformEq ∩ ChartMaximality) ∩ hSq2 ∩ ScaledFormElimination ∩ W, halfSupportIntegral ∩ hTransformEq ∩ ChartMaximality, f1, f2, hCombined3, hUo, hV,
    ⟨⟨⟨⟨htLower, ?_⟩, hSq⟩, hCube2⟩, hWAux2⟩, ⟨⟨hy1, hy2⟩, hCubeBound3⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    hDerivEq9.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ halfSupportIntegral ∩ hTransformEq ∩ ChartMaximality
    rw [hFixedEq]
    exact ⟨⟨hy1, hy2⟩, hCubeBound3⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ hdNonneg (f2 a) = a := hWRange ha.2
    have hB' : hstrict.localInverse f2 _ _ hdNonneg (f2 b) = b := hWRange hb.2
    rw [← hA, hab, hB']
  · intro χ hChiMem4 hChiY
    exact ⟨(h1 χ hChiMem4.1.1.1.1 hChiY.1.1).1, (h2 χ hChiMem4.1.1.2 hChiY.1.2).1,
      (h2 χ hChiMem4.1.1.2 hChiY.1.2).2, (h3 χ hChiMem4.1.2 hChiY.2).1⟩
  · intro z hz hg
    obtain ⟨χ, hChiMem4, hChiY⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, hChiMem4, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← hChiMem4]
      exact (h1 χ (hChiMem4 ▸ hz.1.1.1.1) hChiY).1
    rw [this]
    exact hz.1.1.1.2

end complex_embedding_charts

theorem complex_embedding_charts : CommonPointwiseOfComplexBranches := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.hExtension12 F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have hAdjoinTop27 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨dy, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨ds, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V yFun uFun fs hUo hVo htU hyV hfy hfu hAnalytic59 hinj hVal2 hex using
    fun χ₀ => complex_embedding_charts.chart2 hB hK σ ht hAdjoinTop27 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (embeddingsOver K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, hCountBound, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : embeddingsOver K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, hiAux2, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, hiAux2, hi.1, hi.2⟩
  have hTNeZero : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := hCountBound.exists_eq_range hTNeZero
  have hcov' : ∀ χ : embeddingsOver K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ complex_embedding_charts.generic2 σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ yFun (g n) z ∈ V (g k))}
  have hmem : ∀ χ : embeddingsOver K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, complex_embedding_charts.embedding_mem_generic χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(hVal2 _ χ sp.1 sp.2).1]
    exact h.2
  let e : embeddingsOver K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine complex_embedding_charts.embedding_ext_of_two_generators hAdjoinTop27 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(hVal2 _ _ ht' hc.2).1, hc.1, ← (hVal2 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have hAbsBound : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (hVal2 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext hAbsBound hc.1 }
  refine ⟨M, fun n => uFun (g n), fun n => deriv (uFun (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ complex_embedding_charts.generic2 σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ yFun (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (hAnalytic59 (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (complex_embedding_charts.measurable_set_generic σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (hVal2 _ χ sp.1 sp.2).2⟩

end ArithmeticCore.SmoothCurveData
