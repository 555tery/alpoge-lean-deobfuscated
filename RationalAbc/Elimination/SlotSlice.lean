import RationalAbc.Elimination.OneSlotGrid

/-!
# A coefficient slice commutes with translation in its Witt slot

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M36259.
Fix a monomial b in the other slots. Extract the coefficients whose
indices off slot l equal b, retaining the whole polynomial in slot l.
Translation in slot l fixes the other slots and commutes with the slice.
This is the original proof, using the shared standalone Witt definitions.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 75
def slotEmbed {d n : ℕ} (l : Fin d) (v : WittCoordIdx (constantDepth 1 n)) : WittCoordIdx (constantDepth d n) := ⟨(l, v.1.2), v.2⟩

-- Project 11 · P.M00775 · lines 77–81
def SliceCommutesWithTranslation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d n : ℕ) (l : Fin d) (b : WittMultiIndex (constantDepth d n)),
    (∀ v ∈ b.support, v.1.1 ≠ l) → ∃ c : WittCoordinatePolynomial K (constantDepth d n) →ₗ[K] WittCoordinatePolynomial K (constantDepth 1 n),
      (∀ Q I, (c Q).coeff I = Q.coeff (b + Finsupp.mapDomain (slotEmbed l) I)) ∧
      ∀ (Q : WittCoordinatePolynomial K (constantDepth d n)) (z : ℤ), c (translateWitt _ K (integerWittPoint p K (Pi.single l z)) Q) = translateWitt _ K (integerWittPoint p K fun _ => z) (c Q)

-- Pointwise form of the original Witt family map, P.M36453:65–66.
private theorem mapFamily_apply {p : ℕ} [Fact p.Prime] {ι S S' : Type}
    [CommRing S] [CommRing S'] (f : S →+* S') (z : WittFamily p ι S) (i : ι) :
    mapFamily f z i = WittVector.map f (z i) := rfl

section
variable {d n : ℕ}

-- Project 11 · P.M36259 · lines 11–16
private theorem slotEmbed_injective (l : Fin d) : Function.Injective (slotEmbed (n := n) l) := by
  rintro ⟨⟨i, j⟩, hu⟩ ⟨⟨i', j'⟩, hOff⟩ h
  have hj : j = j' := congrArg (fun v : WittCoordIdx (constantDepth d n) => v.1.2) h
  have hi : i = i' := Subsingleton.elim _ _
  subst hi hj
  rfl

-- Project 11 · P.M36259 · lines 18–20
private theorem sliceIndex_injective (l : Fin d) (b : WittMultiIndex (constantDepth d n)) :
    Function.Injective fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (slotEmbed l) I :=
  (add_right_injective b).comp (mapDomain_injective (slotEmbed_injective l))

-- Project 11 · P.M36259 · lines 22–24
private theorem mapDomain_zero_off_slot {l : Fin d} (I : WittMultiIndex (constantDepth 1 n)) {v : WittCoordIdx (constantDepth d n)} (hOff : v.1.1 ≠ l) :
    mapDomain (slotEmbed l) I v = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨_, hu⟩ => hOff (hu ▸ rfl)

-- Project 11 · P.M36259 · lines 26–37
private theorem sliceIndex_eq_iff {l : Fin d} {e b : WittMultiIndex (constantDepth d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) {I J : WittMultiIndex (constantDepth 1 n)} :
    e + mapDomain (slotEmbed l) J = b + mapDomain (slotEmbed l) I ↔ e = b ∧ J = I := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩
  have off : ∀ {a : WittMultiIndex (constantDepth d n)}, (∀ v ∈ a.support, v.1.1 ≠ l) → ∀ u, a (slotEmbed l u) = 0 :=
    fun {a} ha u => notMem_support_iff.1 fun hu => ha _ hu rfl
  have hIJ : J = I := by
    ext u
    have := DFunLike.congr_fun h (slotEmbed l u)
    simpa [off he u, off hb u, mapDomain_apply_of_injective (slotEmbed_injective l)] using this
  subst hIJ
  exact ⟨add_right_cancel h, rfl⟩

end

section
variable {d n : ℕ}

-- Project 11 · P.M36259 · lines 44–58
private theorem coeff_monomial_mul_rename {K : Type} [Field K] {l : Fin d} {e b : WittMultiIndex (constantDepth d n)}
    (he : ∀ v ∈ e.support, v.1.1 ≠ l) (hb : ∀ v ∈ b.support, v.1.1 ≠ l) (r : K) (R : WittCoordinatePolynomial K (constantDepth 1 n))
    (I : WittMultiIndex (constantDepth 1 n)) :
    (monomial e r * rename (slotEmbed l) R).coeff (b + mapDomain (slotEmbed l) I) =
      if e = b then r * R.coeff I else 0 := by
  conv_lhs => rw [R.as_sum]
  simp only [map_sum, rename_monomial, Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    sliceIndex_eq_iff he hb]
  by_cases hEq : e = b
  · simp only [hEq, true_and, ite_true]
    rw [Finset.sum_ite_eq']
    split_ifs with hI
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hI, mul_zero]
  · simp [hEq]

-- Project 11 · P.M36259 · lines 60–75
private theorem split_index (l : Fin d) (a : WittMultiIndex (constantDepth d n)) :
    a = a.filter (fun v => v.1.1 ≠ l) +
      mapDomain (slotEmbed l) (comapDomain (slotEmbed l) a (slotEmbed_injective l).injOn) := by
  ext v
  rw [Finsupp.add_apply, filter_apply]
  by_cases hOff : v.1.1 = l
  · let u : WittCoordIdx (constantDepth 1 n) := ⟨(0, v.1.2), v.2⟩
    have hvu : slotEmbed l u = v := by
      obtain ⟨⟨i, j⟩, h⟩ := v
      dsimp only at hOff
      subst hOff
      rfl
    simp only [hOff, ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
    rw [← hvu, mapDomain_apply_of_injective (slotEmbed_injective l), comapDomain_apply]
  · simp only [hOff, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [mapDomain_zero_off_slot _ hOff, add_zero]

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d n : ℕ}

-- Project 11 · P.M36259 · lines 82–88
private theorem translate_X_off_slot {l : Fin d} (z : ℤ) {v : WittCoordIdx (constantDepth d n)} (hOff : v.1.1 ≠ l) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (X v) = X v := by
  rw [translateWitt, evalWitt_X, Pi.add_apply, mapFamily_apply, integerWittPoint, Pi.single_eq_of_ne hOff, Int.cast_zero, map_zero, zero_add]
  exact Coord.coeff_index v

-- Project 11 · P.M36259 · lines 90–94
private theorem translate_monomial_off_slot {l : Fin d} (z : ℤ) {e : WittMultiIndex (constantDepth d n)} (he : ∀ v ∈ e.support, v.1.1 ≠ l)
    (r : K) : translateWitt _ K (integerWittPoint p K (Pi.single l z)) (monomial e r) = monomial e r := by
  rw [monomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes, map_finsuppProd]
  congr 1
  exact Finsupp.prod_congr fun v hOff => by rw [map_pow, translate_X_off_slot z (he v hOff)]

-- Project 11 · P.M36259 · lines 96–114
private theorem translate_rename_slot (l : Fin d) (z : ℤ) (R : WittCoordinatePolynomial K (constantDepth 1 n)) :
    translateWitt _ K (integerWittPoint p K (Pi.single l z)) (rename (slotEmbed l) R) =
      rename (slotEmbed l) (translateWitt _ K (integerWittPoint p K fun _ => z) R) := by
  have key : (translateWitt (constantDepth d n) K (integerWittPoint p K (Pi.single l z))).comp (rename (slotEmbed (n := n) l)) =
      (rename (slotEmbed (n := n) l)).comp (translateWitt (constantDepth 1 n) K (integerWittPoint p K fun _ => z)) := by
    refine algHom_ext fun u => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, translateWitt, translateWitt, evalWitt_X, evalWitt_X]
    have hw : WittVector.map (rename (slotEmbed (n := n) l) : WittCoordinatePolynomial K (constantDepth 1 n) →ₐ[K] WittCoordinatePolynomial K (constantDepth d n)).toRingHom
        ((mapFamily (C : K →+* WittCoordinatePolynomial K (constantDepth 1 n)) (integerWittPoint p K fun _ => z) + wittVariables p (constantDepth 1 n) K : WittFamily p (Fin 1) _) u.1.1) =
        (mapFamily (C : K →+* WittCoordinatePolynomial K (constantDepth d n)) (integerWittPoint p K (Pi.single l z)) + wittVariables p (constantDepth d n) K : WittFamily p (Fin d) _) l := by
      simp only [Pi.add_apply, map_add, mapFamily_apply, integerWittPoint, Pi.single_eq_same, map_intCast]
      congr 1
      ext1 j
      rw [WittVector.map_coeff]
      by_cases h : j < n
      · rw [Coord.coeff_lt_depth (show j < constantDepth 1 n u.1.1 from h),
          Coord.coeff_lt_depth (show j < constantDepth d n l from h)]
        exact rename_X (slotEmbed (n := n) l)
          (Coord.index u.1.1 j (show j < constantDepth 1 n u.1.1 from h))
      · have h1 : (wittVariables p (constantDepth 1 n) K u.1.1).coeff j = 0 := by
          simp [wittVariables, constantDepth, h]
        have h2 : (wittVariables p (constantDepth d n) K l).coeff j = 0 := by
          simp [wittVariables, constantDepth, h]
        rw [h1, h2, map_zero]
    exact (congrArg (fun w => WittVector.coeff w u.1.2) hw).symm.trans (WittVector.map_coeff _ _ _)
  exact DFunLike.congr_fun key R

end

-- Project 11 · P.M36259 · lines 118–149
theorem slice_commutes_with_translation : SliceCommutesWithTranslation := by
  intro p _ K _ d n l b hb
  let c : WittCoordinatePolynomial K (constantDepth d n) →ₗ[K] WittCoordinatePolynomial K (constantDepth 1 n) :=
    (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
      Finsupp.lcomapDomain (fun I : WittMultiIndex (constantDepth 1 n) => b + mapDomain (slotEmbed l) I) (sliceIndex_injective l b) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap
  refine ⟨c, fun Q I => rfl, fun Q z => ?_⟩
  have hc : ∀ (e : WittMultiIndex (constantDepth d n)), (∀ v ∈ e.support, v.1.1 ≠ l) → ∀ (r : K) (R : WittCoordinatePolynomial K (constantDepth 1 n)),
      c (monomial e r * rename (slotEmbed l) R) =
        if e = b then r • R else 0 := by
    intro e he r R
    refine MvPolynomial.ext _ _ fun I => ?_
    change (monomial e r * rename (slotEmbed l) R).coeff (b + mapDomain (slotEmbed l) I) = _
    rw [coeff_monomial_mul_rename he hb]
    split_ifs
    · rw [coeff_smul, smul_eq_mul]
    · rfl
  induction Q using MvPolynomial.induction_on' with
  | monomial a r =>
    have ha := split_index l a
    have hoff : ∀ v ∈ (a.filter fun v => v.1.1 ≠ l).support, v.1.1 ≠ l := by
      intro v hOff
      rw [support_filter, Finset.mem_filter] at hOff
      exact hOff.2
    have hFactor : monomial a r = monomial (a.filter fun v => v.1.1 ≠ l) r *
        rename (slotEmbed l) (monomial (comapDomain (slotEmbed l) a (slotEmbed_injective l).injOn) 1) := by
      rw [rename_monomial, monomial_mul_monomial, mul_one, ← ha]
    rw [hFactor, map_mul, translate_monomial_off_slot z hoff, translate_rename_slot, hc _ hoff, hc _ hoff]
    split_ifs
    · rw [map_smul]
    · rw [map_zero]
  | add Q R hQ hR => rw [map_add, map_add, hQ, hR, map_add, map_add]

end RationalAbcReading.Elimination
