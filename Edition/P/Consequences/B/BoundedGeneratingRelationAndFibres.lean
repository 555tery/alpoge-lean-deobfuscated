/- Reading edition
Extracts a bounded integer polynomial generating all rational relations of an integral
element over independent parameters, with at most b roots after each specialisation.
-/

module
public import P.Consequences.K.KroneckerSubstitutionFactorBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
open MvPolynomial ArithmeticCore.V.Vojta

theorem eval_option_equiv_left_eq_aeval3 {K ι : Type} [CommRing K] [Algebra ℚ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) ℚ) :
    (optionEquivLeft ℚ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_map_intCastRingHom {K σ : Type} [CommRing K] [Algebra ℚ K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x (P.map (Int.castRingHom ℚ)) = aeval x P := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem exists_bounded_relation_generator {K : Type} [Field K] [CharZero K] {r : ℕ} (y : Fin r → K)
    (hy : AlgebraicIndependent ℚ y) (u : K) (hu : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u) {b : ℕ}
    {R : MvPolynomial (Option (Fin r)) ℤ} (hR : Bounded2 b R) (hRBound : R ≠ 0)
    (hEachNondegenerate : aeval (fun o : Option (Fin r) => o.elim u y) R = 0) :
    ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded2 ((b + 2) ^ (r + 3)) P ∧
      aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
      (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
        P.map (Int.castRingHom ℚ) ∣ Q) ∧
      ∀ (L : Type) [Field L] [CharZero L] (y' : Fin r → L), ∃ s : Finset L, s.card ≤ b ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
  classical
  let A := MvPolynomial (Fin r) ℚ
  letI : Algebra A K := (aeval y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := algebraicIndependent_iff_injective_aeval.1 hy
  have hint : IsIntegral A u := by
    obtain ⟨p, hm, hp⟩ := hu
    refine ⟨p.map hy.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hy.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  set m := minpoly A u with hValMul
  set e := optionEquivLeft ℚ (Fin r)
  have hRealization : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = Polynomial.aeval u (e Q) := fun Q => by
    rw [Polynomial.aeval_def]
    exact (eval_option_equiv_left_eq_aeval3 y u Q).symm
  have hdvd : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → m ∣ e Q := fun Q hQ =>
    minpoly.isIntegrallyClosed_dvd hint (p := e Q) (by rw [← hRealization]; exact hQ)
  have hDvd8 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → e.symm m ∣ Q := fun Q hQ => by
    obtain ⟨S, hS⟩ := hdvd Q hQ
    exact ⟨e.symm S, by apply e.injective; simp [hS]⟩
  set R' := R.map (Int.castRingHom ℚ)
  have hEvalRPrimeZero : aeval (fun o : Option (Fin r) => o.elim u y) R' = 0 := by rw [aeval_map_intCastRingHom]; exact hEachNondegenerate
  have hRNonneg2 : R' ≠ 0 := fun h => hRBound (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa [R'] using h))
  obtain ⟨P, c, hc, hPc, hPb⟩ := exists_bounded_integral_factor hR hRBound (hDvd8 R' hEvalRPrimeZero)
  rw [Fintype.card_option, Fintype.card_fin] at hPb
  have hunit : IsUnit (C c : MvPolynomial (Option (Fin r)) ℚ) := (isUnit_iff_ne_zero.mpr hc).map C
  have hmP : ∀ x : Option (Fin r) → K, aeval x P = c • aeval x (e.symm m) := fun x => by
    rw [← aeval_map_intCastRingHom, hPc, map_mul, aeval_C, Algebra.smul_def]
  refine ⟨P, hPb, ?_, fun Q hQ => ?_, fun L _ _ y' => ?_⟩
  · rw [hmP, hRealization, AlgEquiv.apply_symm_apply, minpoly.aeval, smul_zero]
  · rw [hPc]
    exact hunit.mul_left_dvd.mpr (hDvd8 Q hQ)
  ·
    let φ : A →+* L := (aeval y' : A →ₐ[ℚ] L).toRingHom
    let p : Polynomial L := (Polynomial.C (c : L)) * m.map φ
    have hMon : (m.map φ).Monic := (minpoly.monic hint).map φ
    have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hc)) hMon.ne_zero
    have hEvalEq31 : ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = p.eval α := fun α => by
      rw [← aeval_map_intCastRingHom, hPc, map_mul, aeval_C, ← eval_option_equiv_left_eq_aeval3 y' α, AlgEquiv.apply_symm_apply]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, eq_ratCast]
      rfl
    have hdeg : p.natDegree ≤ b := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast hc), (minpoly.monic hint).natDegree_map φ]
      have hNonzero : e R' ≠ 0 := fun h => hRNonneg2 (e.injective (by simpa using h))
      refine (Polynomial.natDegree_le_of_dvd (hdvd R' hEvalRPrimeZero) hNonzero).trans ?_
      rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hR.1)
    refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans hdeg),
      fun α hα => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, ← hEvalEq31]
    exact hα

end ArithmeticResults.LogCotangent2.NormalizationToSpecialisation
