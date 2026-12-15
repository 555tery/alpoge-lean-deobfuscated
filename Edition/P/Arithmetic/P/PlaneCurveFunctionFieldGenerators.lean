/- Reading edition
Relates an irreducible plane equation to the function field extension degree, constructs a
filtration with shifted reciprocal parameter, and proves separability for a full-degree
generator relation.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel
import P.AdditionalResults.N.NormalizedDerivationsAndSeparation

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D
open scoped IntermediateField.algebraAdjoinAdjoin

section CommutativeRings
variable {R : Type*} [CommRing R]

private def fromBivariate : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private def bivariateEquiv2 : MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  RingEquiv.ofRingHom (MvPolynomial.eval₂Hom ((C : R[X] →+* R[X][X]).comp C) ![C X, X]) fromBivariate
    (by
      refine ringHom_ext' (ringHom_ext (fun a => ?_) ?_) ?_ <;> simp [fromBivariate])
    (by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [fromBivariate]
      · fin_cases i <;> simp [fromBivariate])

private theorem bivariate_equiv_apply (G : MvPolynomial (Fin 2) R) : bivariateEquiv2 G = toBivariate4 G := rfl

end CommutativeRings

variable {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

private theorem eval_to_bivariate_eq_aeval (x y : Ω) (G : MvPolynomial (Fin 2) AlgNumbers) :
    (toBivariate4 G).eval₂ (aeval x).toRingHom y = MvPolynomial.aeval ![x, y] G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [toBivariate4]
  | add p q hp hq => simp_all [toBivariate4]
  | mul_X p i hp => fin_cases i <;> simp_all [toBivariate4]

private theorem integral_and_finrank_of_irreducible_relation2 (F : MvPolynomial (Fin 2) AlgNumbers) (x y : Ω) (hx : Transcendental AlgNumbers x)
    (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    IsIntegral AlgNumbers⟮x⟯ y ∧ finrank AlgNumbers⟮x⟯ AlgNumbers⟮x⟯⟮y⟯ = (toBivariate4 F).natDegree := by
  have : UniqueFactorizationMonoid (Algebra.adjoin AlgNumbers {x}) := hx.uniqueFactorizationMonoid_adjoin
  let e := algEquivOfTranscendental AlgNumbers x hx
  let φ := (toBivariate4 F).map (e : AlgNumbers[X] →+* Algebra.adjoin AlgNumbers {x})
  have hPhiIrreducible : Irreducible φ := by
    rw [show φ = mapEquiv e.toRingEquiv (toBivariate4 F) from rfl, MulEquiv.irreducible_iff,
      ← bivariate_equiv_apply, MulEquiv.irreducible_iff]
    exact hirr
  have hPhiNatDegree : φ.natDegree = (toBivariate4 F).natDegree := natDegree_map_eq_of_injective e.injective _
  have hF' := hF
  rw [← eval_to_bivariate_eq_aeval] at hF'
  have hNatDegree2 : (toBivariate4 F).natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C] at hF'
    have hc : (toBivariate4 F).coeff 0 = 0 := transcendental_iff_injective.1 hx (by simpa using hF')
    apply hirr.ne_zero
    apply bivariateEquiv2.injective
    rw [bivariate_equiv_apply, map_zero, eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  have hprim : φ.IsPrimitive := hPhiIrreducible.isPrimitive (by rwa [hPhiNatDegree])
  let ψ := φ.map (algebraMap (Algebra.adjoin AlgNumbers {x}) AlgNumbers⟮x⟯)
  have hIrred5 : Irreducible ψ := (hprim.irreducible_iff_irreducible_map_fraction_map (K := AlgNumbers⟮x⟯)).1 hPhiIrreducible
  have hPsiNatDegree : ψ.natDegree = (toBivariate4 F).natDegree := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ AlgNumbers⟮x⟯), hPhiNatDegree]
  have hcomp : ((algebraMap AlgNumbers⟮x⟯ Ω).comp (algebraMap (Algebra.adjoin AlgNumbers {x}) AlgNumbers⟮x⟯)).comp
      (e : AlgNumbers[X] →+* Algebra.adjoin AlgNumbers {x}) = (aeval x).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [e]
  have hAevalZero13 : aeval y ψ = 0 := by
    rw [aeval_def, eval₂_map, eval₂_map, hcomp]
    exact hF'
  have hint : IsIntegral AlgNumbers⟮x⟯ y := (show IsAlgebraic AlgNumbers⟮x⟯ y from ⟨ψ, hIrred5.ne_zero, hAevalZero13⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [adjoin.finrank hint, ← minpoly.eq_of_irreducible hIrred5 hAevalZero13,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 hIrred5.ne_zero)), hPsiNatDegree]

theorem exists_analytic_tangent_curve (F : MvPolynomial (Fin 2) AlgNumbers) (x y : Ω) (e : AlgNumbers) (hx : Transcendental AlgNumbers x)
    (hgen : AlgNumbers⟮x, y⟯ = ⊤) (hF : MvPolynomial.aeval ![x, y] F = 0) (hirr : Irreducible F) :
    ∃ C : SaturatedFiltration Ω, C.t = (x - algebraMap AlgNumbers Ω e)⁻¹ ∧ C.coveringDegree = (toBivariate4 F).natDegree := by
  set t := (x - algebraMap AlgNumbers Ω e)⁻¹
  have hxt : x = t⁻¹ + algebraMap AlgNumbers Ω e := by simp [t]
  have heq : AlgNumbers⟮t⟯ = AlgNumbers⟮x⟯ := by
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · exact inv_mem (sub_mem (mem_adjoin_simple_self AlgNumbers x) (IntermediateField.algebraMap_mem _ e))
    · rw [hxt]
      exact add_mem (inv_mem (mem_adjoin_simple_self AlgNumbers t)) (IntermediateField.algebraMap_mem _ e)
  have hTTranscendental : Transcendental AlgNumbers t := fun h => hx (by rw [hxt]; exact h.inv.add (isAlgebraic_algebraMap e))
  obtain ⟨hint, hNatDegree2⟩ := integral_and_finrank_of_irreducible_relation2 F x y hx hF hirr
  have htop : AlgNumbers⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgNumbers), adjoin_simple_adjoin_simple, hgen]
  have hOmegaFiniteDimensional : FiniteDimensional AlgNumbers⟮x⟯ Ω := by
    have := adjoin.finiteDimensional hint
    rw [htop] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have hOmegaFinrank : finrank AlgNumbers⟮x⟯ Ω = (toBivariate4 F).natDegree := by rw [← finrank_top', ← htop, hNatDegree2]
  have hfin : FiniteDimensional AlgNumbers⟮t⟯ Ω := by rw [heq]; exact hOmegaFiniteDimensional
  have hrank : finrank AlgNumbers⟮t⟯ Ω = (toBivariate4 F).natDegree := by rw [heq]; exact hOmegaFinrank
  have : coordinateData.V.hasGraphSizeBound AlgNumbers Ω := ⟨⟨t, hTTranscendental, hfin⟩⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgNumbers Ω).injective
  have hsep : FunctionFields.IsSeparatingElement AlgNumbers t := ⟨hTTranscendental, inferInstance⟩
  exact ⟨⟨t, hTTranscendental, hfin, FunctionFields.derivativeWrt AlgNumbers t, FunctionFields.derivative_self hsep⟩, rfl, hrank⟩

theorem adjoin_inv_sub_and_mul_eq_top (x y a : Ω) (e : AlgNumbers) (hgen : AlgNumbers⟮x, y⟯ = ⊤) (ha : a ≠ 0) (hax : a ∈ AlgNumbers⟮x⟯) :
    AlgNumbers⟮(x - algebraMap AlgNumbers Ω e)⁻¹, a * y⟯ = ⊤ := by
  set L := AlgNumbers⟮(x - algebraMap AlgNumbers Ω e)⁻¹, a * y⟯
  have ht : (x - algebraMap AlgNumbers Ω e)⁻¹ ∈ L := subset_adjoin _ _ (by simp)
  have hay : a * y ∈ L := subset_adjoin _ _ (by simp)
  have hxL : x ∈ L := by simpa using add_mem (inv_mem ht) (IntermediateField.algebraMap_mem L e)
  have hAMemL : a ∈ L := adjoin_simple_le_iff.2 hxL hax
  have hyL : y ∈ L := by
    have := mul_mem (inv_mem hAMemL) hay
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  rw [eq_top_iff, ← hgen, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨hxL, hyL⟩

theorem separable_map_of_monic_generator_relation (C : SaturatedFiltration Ω) (p : AlgNumbers[X][X]) (hp : p.Monic) (y₁ : Ω)
    (h : p.eval₂ (aeval C.t).toRingHom y₁ = 0) (hNatDegree2 : p.natDegree = C.coveringDegree) (hgen : AlgNumbers⟮C.t, y₁⟯ = ⊤) :
    (p.map (aeval C.t).toRingHom).Separable := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap AlgNumbers Ω).injective
  let f : AlgNumbers[X] →+* AlgNumbers⟮C.t⟯ := (aeval (AdjoinSimple.gen AlgNumbers C.t)).toRingHom
  have hf : (algebraMap AlgNumbers⟮C.t⟯ Ω).comp f = (aeval C.t).toRingHom := by
    refine ringHom_ext (fun a => ?_) ?_ <;> simp [f]
  have hq : (p.map f).Monic := hp.map f
  have hAevalZero13 : aeval y₁ (p.map f) = 0 := by
    rw [aeval_def, eval₂_map, hf]
    exact h
  have hint : IsIntegral AlgNumbers⟮C.t⟯ y₁ := ⟨p.map f, hq, hAevalZero13⟩
  have htop : AlgNumbers⟮C.t⟯⟮y₁⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := AlgNumbers), adjoin_simple_adjoin_simple, hgen]
  have hMapNatDegreeEq : (p.map f).natDegree = (minpoly AlgNumbers⟮C.t⟯ y₁).natDegree := by
    rw [hp.natDegree_map f, hNatDegree2, SaturatedFiltration.coveringDegree, ← adjoin.finrank hint, htop, finrank_top']
  have hMapEqMinpoly : p.map f = minpoly AlgNumbers⟮C.t⟯ y₁ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq (minpoly.dvd _ _ hAevalZero13) hMapNatDegreeEq.le
  rw [← hf, ← Polynomial.map_map, hMapEqMinpoly]
  exact (minpoly.irreducible hint).separable.map

end ArithmeticCore.PlaneModel2
