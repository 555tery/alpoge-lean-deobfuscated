/- Reading edition
Constructs a polynomial generating all relations between two field elements and bounds its
degrees using extension degrees over the individual generators.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



namespace pair_relations_of_field_structure

open IntermediateField

theorem totalDegree_le_sum_degreeOf_pair {E : Type} [Field E] (P : MvPolynomial (Fin 2) E) :
    P.totalDegree ≤ P.degreeOf 0 + P.degreeOf 1 := by
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  exact add_le_add (MvPolynomial.monomial_le_degreeOf 0 hm) (MvPolynomial.monomial_le_degreeOf 1 hm)

theorem degree_of_le_of_dvd {E : Type} [Field E] {P R : MvPolynomial (Fin 2) E} (h : P ∣ R)
    (hR : R ≠ 0) (i : Fin 2) : P.degreeOf i ≤ R.degreeOf i := by
  obtain ⟨S, rfl⟩ := h
  have hS : S ≠ 0 := right_ne_zero_of_mul hR
  have hP : P ≠ 0 := left_ne_zero_of_mul hR
  set f := Equiv.swap (0 : Fin 2) i
  have hf : f i = 0 := Equiv.swap_apply_right 0 i
  have key : ∀ Q : MvPolynomial (Fin 2) E, Q.degreeOf i =
      (MvPolynomial.finSuccEquiv E 1 (MvPolynomial.rename f Q)).natDegree := by
    intro Q
    rw [MvPolynomial.natDegree_finSuccEquiv, ← hf,
      MvPolynomial.degreeOf_rename_of_injective f.injective]
  have hNonzero : ∀ Q : MvPolynomial (Fin 2) E, Q ≠ 0 →
      MvPolynomial.finSuccEquiv E 1 (MvPolynomial.rename f Q) ≠ 0 := by
    intro Q hQ
    rw [Ne, AddEquivClass.map_eq_zero_iff]
    exact fun h => hQ (MvPolynomial.rename_injective f f.injective (by simpa using h))
  rw [key, key, map_mul, map_mul, Polynomial.natDegree_mul (hNonzero P hP) (hNonzero S hS)]
  exact Nat.le_add_right _ _

theorem exists_bounded_degree_defining_relation {E L : Type} [Field E] [Field L] [Algebra E L] (x y : L) (n : ℕ)
    (hx : Transcendental E x) (hfin : FiniteDimensional E⟮x⟯ L)
    (hn : Module.finrank E⟮x⟯ L ≤ n) :
    ∃ P : MvPolynomial (Fin 2) E, P ≠ 0 ∧ MvPolynomial.aeval ![y, x] P = 0 ∧
      P.degreeOf 0 ≤ n ∧
      ∀ Q : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![y, x] Q = 0 → P ∣ Q := by
  classical
  have := hfin
  let x' : E⟮x⟯ := ⟨x, mem_adjoin_simple_self E x⟩
  let : Algebra (MvPolynomial (Fin 1) E) E⟮x⟯ :=
    (MvPolynomial.aeval (R := E) fun _ : Fin 1 => x').toRingHom.toAlgebra
  have hMapEq12 : ∀ a : MvPolynomial (Fin 1) E,
      algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ a = MvPolynomial.aeval (fun _ => x') a :=
    fun _ => rfl
  have hx' : Transcendental E x' :=
    (transcendental_algebraMap_iff (R := E) (a := x') (algebraMap E⟮x⟯ L).injective).mp hx
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) :=
    algebraicIndependent_iff_injective_aeval.mp
      ((algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => x')).mpr hx')
  have : FaithfulSMul (MvPolynomial (Fin 1) E) E⟮x⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hcoe : ∀ p : Polynomial E, ((Polynomial.aeval x' p : E⟮x⟯) : L) = Polynomial.aeval x p := by
    intro p
    change IsScalarTower.toAlgHom E E⟮x⟯ L (Polynomial.aeval x' p) = _
    rw [← Polynomial.aeval_algHom_apply]
    rfl
  have : IsFractionRing (MvPolynomial (Fin 1) E) E⟮x⟯ := by
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
    refine ⟨r.toMvPolynomial 0, s.toMvPolynomial 0, Subtype.ext ?_⟩
    rw [hrs, IntermediateField.coe_div, hMapEq12, hMapEq12, MvPolynomial.aeval_toMvPolynomial,
      MvPolynomial.aeval_toMvPolynomial, hcoe, hcoe]
  let : NormalizedGCDMonoid (MvPolynomial (Fin 1) E) := Nonempty.some inferInstance
  have hint : IsIntegral E⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have hm0 : minpoly E⟮x⟯ y ≠ 0 := minpoly.ne_zero hint
  have hmn : (minpoly E⟮x⟯ y).natDegree ≤ n := (minpoly.natDegree_le y).trans hn
  obtain ⟨c, hc0, hc⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin 1) E)) (minpoly E⟮x⟯ y)
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hc
  set p0 := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin 1) E))
    (minpoly E⟮x⟯ y) with hpDef2
  set p := p0.primPart with hpDef
  have hp : p.IsPrimitive := Polynomial.isPrimitive_primPart p0
  have hpZeroNe : p0 ≠ 0 := fun h =>
    hm0 ((IsFractionRing.integerNormalization_eq_zero_iff (A := MvPolynomial (Fin 1) E)
      (K := E⟮x⟯)).mp h)
  set k := algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ p0.content with hkDef2
  have hk : k ≠ 0 := by
    rw [hkDef2, map_ne_zero_iff _ hinj, Ne, Polynomial.content_eq_zero_iff]; exact hpZeroNe
  set c' := algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯ c with hcPrimeEq
  have hc' : c' ≠ 0 := by
    rw [hcPrimeEq, map_ne_zero_iff _ hinj]; exact nonZeroDivisors.ne_zero hc0
  have h1 : Polynomial.C k * p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) =
      Polynomial.C c' * minpoly E⟮x⟯ y := by
    rw [← hc]
    conv_rhs => rw [p0.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, Polynomial.map_C]
  set u := k⁻¹ * c' with huEq
  have hu : u ≠ 0 := mul_ne_zero (inv_ne_zero hk) hc'
  have hpPow : p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) =
      Polynomial.C u * minpoly E⟮x⟯ y := by
    calc p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯)
        = Polynomial.C k⁻¹ * (Polynomial.C k * p.map (algebraMap _ E⟮x⟯)) := by
          rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hk, Polynomial.C_1, one_mul]
      _ = Polynomial.C u * minpoly E⟮x⟯ y := by
          rw [h1, ← mul_assoc, ← Polynomial.C_mul]
  have hpdvd : p.map (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯) ∣ minpoly E⟮x⟯ y :=
    ⟨Polynomial.C u⁻¹, by
      rw [hpPow, mul_right_comm, ← Polynomial.C_mul, mul_inv_cancel₀ hu, Polynomial.C_1, one_mul]⟩
  have hRealization : ∀ Q : MvPolynomial (Fin 2) E, MvPolynomial.aeval ![y, x] Q =
      Polynomial.aeval y ((MvPolynomial.finSuccEquiv E 1 Q).map
        (algebraMap (MvPolynomial (Fin 1) E) E⟮x⟯)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
        Polynomial.algebraMap_apply, Polynomial.map_C, Polynomial.aeval_C, hMapEq12,
        AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, Polynomial.map_mul, map_mul, hp]
      congr 1
      fin_cases i
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · change MvPolynomial.aeval ![y, x] (MvPolynomial.X (Fin.succ 0)) =
          Polynomial.aeval y (Polynomial.map _
            (MvPolynomial.finSuccEquiv E 1 (MvPolynomial.X (Fin.succ 0))))
        rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C, hMapEq12,
          MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rfl
  refine ⟨(MvPolynomial.finSuccEquiv E 1).symm p, ?_, ?_, ?_, ?_⟩
  · rw [Ne, AddEquivClass.map_eq_zero_iff]; exact hp.ne_zero
  · rw [hRealization, AlgEquiv.apply_symm_apply, hpPow, map_mul, minpoly.aeval, mul_zero]
  · rw [← MvPolynomial.natDegree_finSuccEquiv, AlgEquiv.apply_symm_apply,
      ← Polynomial.natDegree_map_eq_of_injective hinj, hpPow, Polynomial.natDegree_C_mul hu]
    exact hmn
  · intro Q hQ
    rw [hRealization] at hQ
    have h2 := hp.dvd_of_fraction_map_dvd_fraction_map (hpdvd.trans (minpoly.dvd _ _ hQ))
    simpa using map_dvd (MvPolynomial.finSuccEquiv E 1).symm h2

end pair_relations_of_field_structure

theorem pair_relations_of_field_structure : minimalVectorStep := by
  intro _ E L _ _ _ n z hz
  obtain ⟨h0t, hZeroF, hnBase⟩ := hz 0
  obtain ⟨h1t, h1f, hC1_2⟩ := hz 1
  obtain ⟨P, hP0, hPz, hNatDegEq, hIdealDvd⟩ := pair_relations_of_field_structure.exists_bounded_degree_defining_relation (z 1) (z 0) n h1t h1f hC1_2
  obtain ⟨P', hPolyNeZero, hPPrimeAux3, hPCoeff, -⟩ := pair_relations_of_field_structure.exists_bounded_degree_defining_relation (z 0) (z 1) n h0t hZeroF hnBase
  have hz' : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
  have hR : MvPolynomial.aeval ![z 0, z 1] (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P') =
      0 := by
    have hc : (![z 0, z 1] ∘ Equiv.swap (0 : Fin 2) 1) = ![z 1, z 0] := by
      ext i; fin_cases i <;> simp
    rw [MvPolynomial.aeval_rename, hc]
    exact hPPrimeAux3
  have hRBound : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P' ≠ 0 := fun h =>
    hPolyNeZero (MvPolynomial.rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h))
  have hRAux : (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P').degreeOf 1 ≤ n := by
    have h := MvPolynomial.degreeOf_rename_of_injective (p := P')
      (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 0
    rw [Equiv.swap_apply_left] at h
    rw [h]; exact hPCoeff
  have h1 := pair_relations_of_field_structure.degree_of_le_of_dvd (hIdealDvd _ hR) hRBound 1
  refine ⟨P, hP0, ?_, ?_⟩
  · have := pair_relations_of_field_structure.totalDegree_le_sum_degreeOf_pair P; omega
  · rw [hz']; exact hPz

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
