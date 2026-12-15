/- Reading edition
Constructs a linear map extracting coefficients outside one Witt slot and proves that it
intertwines integer translation in that slot with single-slot translation.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

section
variable {d n : ℕ}

private theorem retarget_coord_injective (l : Fin d) : Function.Injective (embedWittCoord (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hWitness⟩ h
  have hj : j = j' := congrArg (fun v : CoordIndex (constantDepth d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

private theorem add_retarget_index_injective (l : Fin d) (b : WittMultiIndex (constantDepth d n)) :
    Function.Injective fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (embedWittCoord l) I :=
  (add_right_injective b).comp (mapDomain_injective (retarget_coord_injective l))

private theorem retarget_index_eq_zero_off_slot {l : Fin d} (I : WittMultiIndex (constantDepth 1 n)) {v :
    CoordIndex (constantDepth d n)} (hWitness : v.1.1 ≠ l) :
    mapDomain (embedWittCoord l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hWitness (hu ▸ rfl)

private theorem add_retarget_eq_iff {l : Fin d} {e b : WittMultiIndex (constantDepth d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : WittMultiIndex (constantDepth 1 n)} :
    e + mapDomain (embedWittCoord l) J = b + mapDomain (embedWittCoord l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : WittMultiIndex (constantDepth d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (embedWittCoord l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hJEqI : J = I := by
    ext u
    have := DFunLike.congr_fun h (embedWittCoord l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (retarget_coord_injective l)] using this
  subst hJEqI
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

private theorem coeff_monomial_mul_retarget {K : Type} [Field K] {l : Fin d} {e b : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : CoordPolynomial K (constantDepth 1 n))
    (I : WittMultiIndex (constantDepth 1 n)) :
    (monomial e r * rename (embedWittCoord l) R).coeff (b + mapDomain (embedWittCoord l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    add_retarget_eq_iff he hb]
  by_cases hEqB : e = b
  · simp only [hEqB, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [hEqB]

private theorem index_eq_off_slot_add_retarget (l : Fin d) (a : WittMultiIndex (constantDepth d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (embedWittCoord l) (comapDomain (embedWittCoord l) a (retarget_coord_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hWitness : v.1.1 = l
  · let u : CoordIndex (constantDepth 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : embedWittCoord l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hWitness
      subst hWitness
      rfl
    simp only [hWitness, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (retarget_coord_injective l), comapDomain_apply]
  · simp only [hWitness, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [retarget_index_eq_zero_off_slot _ hWitness, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

private theorem translate_single_X_off_slot {l : Fin d} (z : ℤ) {v : CoordIndex (constantDepth d n)} (hWitness : v.1.1 ≠ l) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (X v) = X v := by
  rw [translateWitt, ev_X, Pi.add_apply, CoordinateFamily.map_integer_family, integerWittPoint,
      Pi.single_eq_of_ne hWitness, Int.cast_zero, zero_add, wittVariables,
    WittVector.coeff_mk]
  split_ifs with h
  · rfl
  · exact absurd v.2 h

private theorem translate_single_monomial_off_slot {l : Fin d} (z : ℤ) {e : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : translateWitt _ K (integerWittPoint p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hWitness => by rw [map_pow, translate_single_X_off_slot z (he v hWitness)]

private theorem translate_single_rename_retarget (l : Fin d) (z : ℤ) (R : CoordPolynomial K (constantDepth 1 n)) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (rename (embedWittCoord l) R) =
      rename (embedWittCoord l) (translateWitt _ K (integerWittPoint p K fun _ => z) R) := by
  have key : (translateWitt (constantDepth d n) K (integerWittPoint p K (Pi.single l z))).comp (rename (embedWittCoord (n := n) l)) =
      (rename (embedWittCoord (n := n) l)).comp (translateWitt (constantDepth 1 n) K (integerWittPoint p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, translateWitt, translateWitt, ev_X, ev_X]
    have hw : WittVector.map (rename (embedWittCoord (n :=
        n) l) : CoordPolynomial K (constantDepth 1 n) →ₐ[K] CoordPolynomial K (constantDepth d n)).toRingHom
        ((CoordinateFamily.map (C : K →+* CoordPolynomial K (constantDepth 1 n)) (integerWittPoint p K fun _ =>
            z) + wittVariables p (constantDepth 1 n) K : CoordinateFamily p (Fin 1) _) u.1.1) =
        (CoordinateFamily.map (C : K →+* CoordPolynomial K (constantDepth d n)) (integerWittPoint p K (Pi.single l z)) +
            wittVariables p (constantDepth d n) K : CoordinateFamily p (Fin d) _) l := by
      rw [Pi.add_apply, Pi.add_apply, map_add, CoordinateFamily.map_integer_family, CoordinateFamily.map_integer_family,
          integerWittPoint, integerWittPoint, map_intCast, Pi.single_eq_same]
      congr 1
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff, wittVariables, wittVariables, WittVector.coeff_mk, WittVector.coeff_mk]
      split_ifs with h
      · exact rename_X (embedWittCoord l) _
      · exact map_zero (rename (embedWittCoord (n := n) l))
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

theorem sliceCommutesWithTranslation : TranslationCompatibleCoeffSlice := by
  intro p _ K _ d n l b hb
  let c : CoordPolynomial K (constantDepth d n) →ₗ[K] CoordPolynomial K (constantDepth 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (embedWittCoord l) I)
          (add_retarget_index_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : WittMultiIndex (constantDepth d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R :
      CoordPolynomial K (constantDepth 1 n)),
      c (monomial e r * rename (embedWittCoord l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (embedWittCoord l) R).coeff (b + mapDomain (embedWittCoord l) I) = _
    rw [coeff_monomial_mul_retarget he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := index_eq_off_slot_add_retarget l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hWitness
      rw [support_filter, Finset.mem_filter] at hWitness
      exact hWitness.2
    have hMonomialSplit : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (embedWittCoord l) (monomial (comapDomain (embedWittCoord l) a (retarget_coord_injective l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hMonomialSplit, map_mul, translate_single_monomial_off_slot z hoff, translate_single_rename_retarget, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end ArithmeticCore.PolynomialElimination
