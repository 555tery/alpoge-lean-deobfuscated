/- Reading edition
Uses irreducibility and extension of ring maps to transfer the exceptional eighth-power
relations from a transcendental curve point to the frame tuple over an algebraic closure.
-/

import P.Arithmetic.U.UniformQuadrupleHeightReduction

noncomputable section

namespace ArithmeticCore.DiophantineExamples.Field

open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth
    ArithmeticCore.DiophantineExamples.ExplicitInequalities2 IntermediateField NumberField Height Module
open IsDedekindDomain GaussNorm

namespace generic_relation_specialization

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem irreducible_dvd_of_aeval_eq_zero {ι k K : Type*} [Field k] [Field K] [Algebra k K] {a : ι → K}
    {F p : MvPolynomial ι k} (hF : Irreducible F) (i : ι)
    (H : AlgebraicIndependent k fun x : {j | j ≠ i} ↦ a x) (hFa : aeval a F = 0)
    (hpa : aeval a p = 0) : F ∣ p := by
  classical
  have hc : a '' {i}ᶜ = Set.range (fun x : {j | j ≠ i} ↦ a x) := by ext; simp
  let d : {j // j ≠ i} ≃ {j | j ≠ i} := .subtypeEquivRight (by simp)
  let hEvalAux7 := (renameEquiv k d).trans <|
    H.aevalEquiv.trans (Subalgebra.equivOfEq _ _ congr(Algebra.adjoin k $hc.symm))
  let E := ((renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k _)).trans
      (Polynomial.mapAlgEquiv hEvalAux7)
  have hE : ∀ q, toPolynomialAdjoinImageCompl q a i = E q := by
    intro q
    unfold toPolynomialAdjoinImageCompl
    simp only [E, AlgEquiv.trans_apply]
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.coe_mapAlgHom]
    refine congrFun (congrArg Polynomial.map ?_) _
    ext <;> simp [d, hEvalAux7]
  have : UniqueFactorizationMonoid (Algebra.adjoin k (a '' {i}ᶜ)) :=
    hEvalAux7.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hirr : Irreducible (E F) := hE F ▸ irreducible_toPolynomialAdjoinImageCompl hF i H
  have hRootF : Polynomial.aeval (a i) (E F) = 0 :=
    hE F ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hFa i
  have hRootP : Polynomial.aeval (a i) (E p) = 0 :=
    hE p ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hpa i
  have hdeg : (E F).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at hRootF
    have h1 : (E F).coeff 0 = 0 := Subtype.ext (by simpa using hRootF)
    apply hirr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h1, map_zero]
  have hprim := hirr.isPrimitive hdeg
  have hIrredMap : Irreducible ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have hrBound : Polynomial.aeval (a i) ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hRootF
  have hpSpec : Polynomial.aeval (a i) ((E p).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact hRootP
  obtain ⟨Q, hQ⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map
    ((Dvd.intro _ (minpoly.eq_of_irreducible hIrredMap hrBound)).trans (minpoly.dvd _ (a i) hpSpec))
  refine ⟨E.symm Q, E.injective ?_⟩
  rw [map_mul, E.apply_symm_apply, ← hQ]

theorem exists_lift_of_isIntegral_to_isAlgClosed {A B M : Type*} [CommRing A] [CommRing B] [Field M] [IsAlgClosed M]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B))
    (φ : A →+* M) : ∃ ψ : B →+* M, ∀ r, ψ (algebraMap A B r) = φ r := by
  classical
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
    (RingHom.ker φ) ⊥ (by
      intro r hr
      have h0 : algebraMap A B r = 0 := hr
      rw [hinj (h0.trans (map_zero _).symm)]
      exact zero_mem _)
  have := hQ
  let χ : A ⧸ Q.comap (algebraMap A B) →+* M := Ideal.Quotient.lift _ φ (fun r hr => by
    rw [← RingHom.mem_ker, ← hQP]; exact hr)
  have hχ : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ Q.under A
    rw [hQP]
    exact hz
  let _ : Algebra (A ⧸ Q.comap (algebraMap A B)) M := χ.toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) M :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hχ
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective)
  let g : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] M := IsAlgClosed.lift
  refine ⟨(g : B ⧸ Q →+* M).comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap A B r) =
      algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, RingHom.coe_coe, g.commutes]
  rfl

theorem specialize_eighth_power_relations {L M : Type} {A : Type*} [Field L] [Field M] [IsAlgClosed M] [CommRing A]
    [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) (φ : A →+* M) (u : Fin 4 → A)
    (h : OctavicParametrization fun i => algebraMap A L (u i)) : OctavicParametrization fun i => φ (u i) := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, hWithin, h1, h2⟩ := h
  have hi : ∀ (t : L) (m : ℕ) (r : A), 0 < m → t ^ m = algebraMap A L r →
      t ∈ integralClosure A L := fun t m r hm ht => IsIntegral.of_pow hm (by
        rw [ht]; exact isIntegral_algebraMap)
  have hinj : Function.Injective (algebraMap A (integralClosure A L)) := by
    intro r s hrs
    exact hA (congrArg (fun z : integralClosure A L => (z : L)) hrs)
  obtain ⟨ψ, hψ⟩ := exists_lift_of_isIntegral_to_isAlgClosed hinj φ
  have key : ∀ (z : integralClosure A L) (m : ℕ) (r : A), (z : L) ^ m = algebraMap A L r →
      ψ z ^ m = φ r := by
    intro z m r hz
    rw [← hψ r, ← map_pow]
    congr 1
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hz)
  obtain ⟨zα, rfl⟩ : ∃ z : integralClosure A L, (z : L) = α :=
    ⟨⟨α, hi α 4 2 (by norm_num) (by rw [hα, map_ofNat])⟩, rfl⟩
  obtain ⟨weightedProjectiveTriple, rfl⟩ : ∃ z : integralClosure A L, (z : L) = A₁ :=
    ⟨⟨A₁, hi A₁ 8 (u (σ 0)) (by norm_num) hA₁⟩, rfl⟩
  obtain ⟨subspaceLiftSum, rfl⟩ : ∃ z : integralClosure A L, (z : L) = B₁ :=
    ⟨⟨B₁, hi B₁ 8 (u (σ 1)) (by norm_num) hB₁⟩, rfl⟩
  obtain ⟨intToComplex, rfl⟩ : ∃ z : integralClosure A L, (z : L) = C₁ :=
    ⟨⟨C₁, hi C₁ 8 (-u (σ 2)) (by norm_num) (by rw [hC₁, map_neg])⟩, rfl⟩
  obtain ⟨extAux, rfl⟩ : ∃ z : integralClosure A L, (z : L) = E₁ :=
    ⟨⟨E₁, hi E₁ 8 (-u (σ 3)) (by norm_num) (by rw [hWithin, map_neg])⟩, rfl⟩
  have r1 : weightedProjectiveTriple ^ 2 + subspaceLiftSum ^ 2 = zα * intToComplex * extAux := Subtype.ext (by push_cast; exact h1)
  have r2 : intToComplex ^ 2 + extAux ^ 2 = zα * weightedProjectiveTriple * subspaceLiftSum := Subtype.ext (by push_cast; exact h2)
  refine ⟨σ, ψ zα, ψ weightedProjectiveTriple, ψ subspaceLiftSum, ψ intToComplex, ψ extAux, ?_,
      key weightedProjectiveTriple 8 _ hA₁, key subspaceLiftSum 8 _ hB₁, ?_, ?_, ?_, ?_⟩
  · rw [key zα 4 2 (by rw [hα, map_ofNat]), map_ofNat]
  · rw [key intToComplex 8 (-u (σ 2)) (by rw [hC₁, map_neg]), map_neg]
  · rw [key extAux 8 (-u (σ 3)) (by rw [hWithin, map_neg]), map_neg]
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r1
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r2

theorem eighth_power_relations_smul {M : Type} [Field M] [IsAlgClosed M] (b : M) (u : Fin 4 → M) (h : OctavicParametrization u) :
    OctavicParametrization fun i => b * u i := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, hWithin, h1, h2⟩ := h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 8)
  refine ⟨σ, α, β * A₁, β * B₁, β * C₁, β * E₁, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hβ, hA₁]
  · rw [mul_pow, hβ, hB₁]
  · rw [mul_pow, hβ, hC₁, mul_neg]
  · rw [mul_pow, hβ, hWithin, mul_neg]
  · linear_combination β ^ 2 * h1
  · linear_combination β ^ 2 * h2

end generic_relation_specialization

theorem generic_relation_specialization : GenericRelationSpecialization := by
  intro F _ _ n Ψ c s b x y hfr L _ _ hxPowPos weierstrassY2 hx hΨ hOn
  classical
  let a : Fin 2 → L := ![hxPowPos, weierstrassY2]
  have hAevalPsi : aeval a (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hΨ
  have hAevalPsiXY : aeval ![x, y] (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hfr.point.2.2
  have hind : AlgebraicIndependent ℚ fun j : {j : Fin 2 | j ≠ 1} ↦ a j := by
    have : Subsingleton {j : Fin 2 | j ≠ 1} := ⟨fun u v => by
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, hWitness⟩
      apply Subtype.ext
      fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl hWitness⟩
    rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 | j ≠ 1})]
    exact hx
  have hKer : ∀ p : MvPolynomial (Fin 2) ℚ, aeval a p = 0 → aeval ![x, y] p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := generic_relation_specialization.irreducible_dvd_of_aeval_eq_zero
        hfr.exists_torsion_mul_eval_ne_zero 1 hind hAevalPsi hp
    rw [map_mul, hAevalPsiXY, zero_mul]
  let hAtZero3 : MvPolynomial (Fin 2) ℚ →+* (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range :=
    (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).rangeRestrict.toRingHom
  have hsurj : Function.Surjective hAtZero3 := AlgHom.rangeRestrict_surjective _
  let evalAt : MvPolynomial (Fin 2) ℚ →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp
      (aeval ![x, y] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom
  have hle : RingHom.ker hAtZero3 ≤ RingHom.ker evalAt := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0 : aeval a p = 0 := congrArg Subtype.val hp
    simp [evalAt, hKer p h0]
  let φ := hAtZero3.liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨evalAt, hle⟩
  have hφ : ∀ p, φ (hAtZero3 p) = evalAt p := fun p =>
    hAtZero3.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨evalAt, hle⟩ p
  let pl : Fin 4 → MvPolynomial (Fin 2) ℚ := fun i =>
    C (c i 0 : ℚ) + C (c i 1 : ℚ) * X 0 + C (c i 2 : ℚ) * X 1
  have hLabelBound : ∀ {R : Type} [Field R] [CharZero R] (u v : R) i,
      aeval ![u, v] (pl i) = ratio_scalar_descends c 1 u v i := by
    intro R _ _ u v i
    simp [pl, ratio_scalar_descends]
  have hAlgebraicCondition : OctavicParametrization fun i => algebraMap (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range L
      (hAtZero3 (pl i)) := by
    convert hOn using 2 with i
    exact hLabelBound hxPowPos weierstrassY2 i
  have hY := generic_relation_specialization.eighth_power_relations_smul (algebraMap F (AlgebraicClosure F) b) _
    (generic_relation_specialization.specialize_eighth_power_relations Subtype.val_injective φ (fun i =>
        hAtZero3 (pl i)) hAlgebraicCondition)
  convert hY using 2 with i
  rw [hfr.point.2.1 i, map_mul, hφ]
  simp only [evalAt, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hLabelBound x y i]

end ArithmeticCore.DiophantineExamples.Field
