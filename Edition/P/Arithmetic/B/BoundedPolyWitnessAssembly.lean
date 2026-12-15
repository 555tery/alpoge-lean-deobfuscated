/- Reading edition
Assembles the bounded-polynomial witness interface from encoded polynomial operations,
polynomial coefficient-norm bound properties, computable polynomial family enumeration,
and the auxiliary enumeration hypothesis.
-/

import P.Arithmetic.B.BoundedPolynomialDerivativesAndRoots

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 V.Vojta PolyClosureStep CoordinateRelationSearchStep

theorem bounded_poly_witness_package : CoordinateRelationSearchStep := by
  intro hC hB hCProp hE
  obtain ⟨E, hComponent, hSpecialized⟩ := hCProp.enumerate
  obtain ⟨t, htc, htSpec⟩ := hE.enumeration (β := SearchProcedure2)
  have hn : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 * q.2 + q.1.2 + 1 :=
    Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.pow (Computable.const 2) Computable.snd) Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.const 1)
  refine ⟨fun q => t (E (2 ^ q.2 * q.2 + q.1.2 + 1), q.1.1),
    htc.comp ((hComponent.comp hn).pair (Computable.fst.comp Computable.fst)), ?_⟩
  intro s N T x hT hD
  by_cases hnd : T.Nodup
  swap
  · exact Or.inl (dependence_bound_of_not_nodup s x hnd)
  have hF : ∀ i, i < N → ∃ F : MvPolynomial (Fin (T.length + 1)) ℤ, F ≠ 0 ∧ Bounded2 s F ∧
      aeval ((fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length) F = 0 := by
    intro i hi
    obtain ⟨F, h0, hb, hz⟩ := hD (i :: T) rfl fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [hi, hT j hj]
    exact ⟨F, h0, hb, by rw [← cons_get_eq_comp_finSuccEquiv]; exact hz⟩
  choose! F hF0 hF2 hFAux4 using hF
  have hPb : ∀ i < N, UnivariateCoefficientBound s (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))) :=
    fun i hi => univariate_coeff_bound_of_bounded2 hB (bounded_rename58 hB (hF2 i hi) _)
  have hP0 : ∀ i < N, optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i)) ≠ 0 := by
    intro i hi h
    apply hF0 i hi
    have h1 := (optionEquivLeft ℤ (Fin T.length)).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  have hRoot5 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom).eval (x i) = 0 := fun i hi => by
    rw [← aeval_option_elim_eq_eval, aeval_rename]
    exact hFAux4 i hi
  by_cases imported_bound_spec : ∀ i < N, aeval (fun l => x (T.get l))
      (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).leadingCoeff ≠ 0
  swap
  · simp only [not_forall, not_not, exists_prop] at imported_bound_spec
    obtain ⟨i, hi, hz⟩ := imported_bound_spec
    exact Or.inl ⟨_, Polynomial.leadingCoeff_ne_zero.2 (hP0 i hi),
      bounded_mono225 hB ((Nat.le_add_left s (s * s)).trans (Nat.le_succ _)) ((hPb i hi).2 _), hz⟩
  refine Or.inr ⟨hnd, ?_⟩
  have hp0 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom) ≠ 0 := fun i hi h => imported_bound_spec i hi (by
    have h1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval fun l => x (T.get l)).toRingHom (imported_bound_spec i hi)
    rw [h, Polynomial.leadingCoeff_zero] at h1
    exact h1.symm)
  have hRep2 : ∀ i, i < N → ∃ c ∈ E (2 ^ s * s + T.length + 1), IsSimpleRootRelation c (x i) (selectCoordinates T x) := by
    intro i hi
    obtain ⟨k, hk, hkReal, hkBound5⟩ := exists_iterate_deriv_simple_root (hp0 i hi) (hRoot5 i hi)
    have hEqOn : k ≤ s := by
      have := (Polynomial.natDegree_map_le (f := (aeval fun l => x (T.get l)).toRingHom)).trans (hPb i hi).1
      omega
    have hH : Bounded2 (2 ^ s * s + T.length + 1) (rename (_root_.finSuccEquiv T.length).symm
        ((pderiv none)^[k] (rename (_root_.finSuccEquiv T.length) (F i)))) :=
      bounded_mono225 hB ((Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) hEqOn)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
        (bounded_rename58 hB (bounded_iterate_pderiv hB none k (bounded_rename58 hB (hF2 i hi) _)) _)
    obtain ⟨c, hcBound, hcSpec⟩ := hSpecialized _ (T.length + 1) (Nat.add_le_add_right (Nat.le_add_left _ _) 1) _ hH
    have h0 : ∀ H : MvPolynomial (Fin (T.length + 1)) ℤ,
        pderiv 0 (rename Fin.val H) = rename Fin.val (pderiv 0 H) := fun H => by
      simpa using pderiv_rename Fin.val_injective (0 : Fin (T.length + 1)) H
    have hAtZero : ∀ D : MvPolynomial (Option (Fin T.length)) ℤ,
        pderiv 0 (rename (_root_.finSuccEquiv T.length).symm D) =
          rename (_root_.finSuccEquiv T.length).symm (pderiv none D) := fun D => by
      simpa using pderiv_rename (_root_.finSuccEquiv T.length).symm.injective none D
    refine ⟨c, hcBound, ?_, ?_⟩
    · rw [val_eq_aeval_val_X hC, hcSpec, aeval_rename, aeval_rename, prepend_select_comp_finSuccEquiv_symm, aeval_option_elim_eq_eval,
        optionEquivLeft_iterate_pderiv_none, ← Polynomial.iterate_derivative_map]
      exact hkReal
    · rw [val_eq_aeval_val_X hC, ev_pderiv hC, hcSpec, h0, aeval_rename, hAtZero, aeval_rename, prepend_select_comp_finSuccEquiv_symm, aeval_option_elim_eq_eval,
        ← Function.iterate_succ_apply' (pderiv none), optionEquivLeft_iterate_pderiv_none,
        ← Polynomial.iterate_derivative_map]
      exact hkBound5
  choose! cd hIndexBound21 hcd using hRep2
  refine ⟨List.ofFn fun j : Fin N => cd j, (htSpec _ _ _).2 ⟨List.length_ofFn, fun b hb => ?_⟩,
    fun i hi => Or.inr ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact hIndexBound21 j j.isLt
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hcd i hi

end ArithmeticCore.SearchHeights2
