/- Reading edition
Represents elements of the predecessor field as quotients of evaluated integer polynomials
and proves injectivity and finite dimensionality results for adjoining the last
coordinate.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.P.PolynomialEliminationAndCoreReduction
import P.AdditionalResults.P.PolynomialScalingAndRootValuations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.X.HomogeneousRatioRelation

open Polynomial CyclicIsogenyBounds.E

abbrev IsIrreducibleClosed (z : ℕ) : Type := {i : Fin 10 // i.val < z}

abbrev PredecessorIndex (z : ℕ) : Type := {i : IsIrreducibleClosed z // i.1.val + 1 < z}

noncomputable def restrictedEval {ValuedField : Type} [Field ValuedField] (z : ℕ) (η : Fin 10 → ValuedField) :
    MvPolynomial (IsIrreducibleClosed z) ℤ →ₐ[ℤ] ValuedField :=
  MvPolynomial.aeval fun i => η i.1

noncomputable def scaledOrbitSet (z : ℕ) : Subring (MvPolynomial (IsIrreducibleClosed z) ℤ) :=
  (MvPolynomial.rename (R := ℤ) (Subtype.val : PredecessorIndex z → IsIrreducibleClosed z)).range.toSubring

theorem aeval_mem_of_coeffs_vars_mem {R ValuedField ι' S : Type} [CommRing R] [Field ValuedField] [Algebra R ValuedField] [SetLike S ValuedField]
    [SubringClass S ValuedField] (T : S)
    (x : ι' → ValuedField) (hx : ∀ i, x i ∈ T) (p : MvPolynomial ι' R)
    (hC : ∀ r : R, algebraMap R ValuedField r ∈ T) : MvPolynomial.aeval x p ∈ T := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.aeval_C]; exact hC r
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hx i)

theorem coordinate_eval_injective {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (hAI : AlgebraicIndependent ℚ (fun i : IsIrreducibleClosed z => η i.1)) : Function.Injective (restrictedEval z η) := by
  intro a b hab
  have h1 := (algebraicIndependent_iff_injective_aeval.1 hAI)
  have h2 : ∀ p : MvPolynomial (IsIrreducibleClosed z) ℤ,
      restrictedEval z η p = MvPolynomial.aeval (fun i : IsIrreducibleClosed z => η i.1)
        (MvPolynomial.map (algebraMap ℤ ℚ) p) := fun p => by
    rw [MvPolynomial.aeval_map_algebraMap]; rfl
  rw [h2, h2] at hab
  exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (h1 hab)

theorem coordinate_mem_predecessor_field {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField) (i : Fin 10)
    (hi : i.val + 1 < z) : η i ∈ predecessorField z η :=
  IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩

theorem coordinate_eval_mem_adjoin_last {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (w : Fin 10) (hw : w.val + 1 = z) (x : MvPolynomial (IsIrreducibleClosed z) ℤ) :
    restrictedEval z η x ∈ Algebra.adjoin (predecessorField z η) {η w} := by
  refine aeval_mem_of_coeffs_vars_mem (R := ℤ) (Algebra.adjoin (predecessorField z η) {η w}) _ (fun i => ?_) x
    (fun r => by rw [eq_intCast]; exact intCast_mem _ r)
  by_cases hi : i.1.val + 1 < z
  · exact Subalgebra.algebraMap_mem _ (⟨η i.1, coordinate_mem_predecessor_field z η i.1 hi⟩ : predecessorField z η)
  · have : i.1 = w := Fin.ext (by have := i.2; omega)
    rw [this]; exact Algebra.self_mem_adjoin_singleton _ _

theorem predecessor_eval_mem_field {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (d : MvPolynomial (IsIrreducibleClosed z) ℤ) (hd : d ∈ scaledOrbitSet z) : restrictedEval z η d ∈ predecessorField z η := by
  have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : PredecessorIndex z → IsIrreducibleClosed z)).range := hd
  obtain ⟨d', rfl⟩ := hd'
  rw [restrictedEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
  have h1 : ∀ i : PredecessorIndex z, ((fun i : IsIrreducibleClosed z => η i.1) ∘ Subtype.val) i ∈ predecessorField z η :=
    fun i => coordinate_mem_predecessor_field z η i.1.1 i.2
  have h2 : ∀ r : ℤ, algebraMap ℤ ValuedField r ∈ predecessorField z η := fun r => by
    rw [eq_intCast]; exact intCast_mem _ r
  exact aeval_mem_of_coeffs_vars_mem (R := ℤ) (S := IntermediateField ℚ ValuedField) (predecessorField z η) _ h1 d' h2

def predecessorFractionSet {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField) : Set ValuedField :=
  {k | ∃ d ∈ scaledOrbitSet z, ∃ x ∈ scaledOrbitSet z, restrictedEval z η d ≠ 0 ∧ restrictedEval z η x = restrictedEval z η d * k}

noncomputable def generatedSubfield2 {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField) :
    IntermediateField ℚ ValuedField where
  carrier := predecessorFractionSet z η
  mul_mem' := by
    rintro a b ⟨d1, hasDerivAt_weighted_term, x1, hx1, hdBound4, h1⟩ ⟨d2, hDistLe5, scaled_C_zero_add_beta_le_C_zero_aux, hx2, hdAux3, h2⟩
    refine ⟨d1 * d2, (scaledOrbitSet z).mul_mem hasDerivAt_weighted_term hDistLe5, x1 * scaled_C_zero_add_beta_le_C_zero_aux, (scaledOrbitSet z).mul_mem hx1 hx2, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hdBound4 hdAux3
    · rw [map_mul, map_mul, h1, h2]; ring
  one_mem' := ⟨1, (scaledOrbitSet z).one_mem, 1, (scaledOrbitSet z).one_mem, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨d1, hasDerivAt_weighted_term, x1, hx1, hdBound4, h1⟩ ⟨d2, hDistLe5, scaled_C_zero_add_beta_le_C_zero_aux, hx2, hdAux3, h2⟩
    refine ⟨d1 * d2, (scaledOrbitSet z).mul_mem hasDerivAt_weighted_term hDistLe5, x1 * d2 + scaled_C_zero_add_beta_le_C_zero_aux * d1,
      (scaledOrbitSet z).add_mem ((scaledOrbitSet z).mul_mem hx1 hDistLe5) ((scaledOrbitSet z).mul_mem hx2 hasDerivAt_weighted_term), ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero hdBound4 hdAux3
    · rw [map_add, map_mul, map_mul, map_mul, h1, h2]; ring
  zero_mem' := ⟨1, (scaledOrbitSet z).one_mem, 0, (scaledOrbitSet z).zero_mem, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.den : MvPolynomial (IsIrreducibleClosed z) ℤ), natCast_mem (scaledOrbitSet z) _,
      (r.num : MvPolynomial (IsIrreducibleClosed z) ℤ), intCast_mem (scaledOrbitSet z) _, ?_, ?_⟩
    · rw [map_natCast]; exact_mod_cast r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast]
      have hd : (r.den : ValuedField) ≠ 0 := by exact_mod_cast r.den_nz
      rw [Rat.cast_def]
      field_simp
  inv_mem' := by
    rintro k ⟨d, hd, x, hx, hPowDvdPow, h⟩
    by_cases hk : k = 0
    · rw [hk, inv_zero]; exact ⟨1, (scaledOrbitSet z).one_mem, 0, (scaledOrbitSet z).zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, d, hd, ?_, ?_⟩
      · rw [h]; exact mul_ne_zero hPowDvdPow hk
      · rw [h]; field_simp

theorem exists_predecessor_fraction {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (k : ValuedField) (hk : k ∈ predecessorField z η) :
    ∃ d ∈ scaledOrbitSet z, ∃ x ∈ scaledOrbitSet z, restrictedEval z η d ≠ 0 ∧ restrictedEval z η x = restrictedEval z η d * k := by
  have hle : predecessorField z η ≤ generatedSubfield2 z η := by
    rw [predecessorField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i.val + 1 < z := hi
    refine ⟨1, (scaledOrbitSet z).one_mem, MvPolynomial.rename Subtype.val
      (MvPolynomial.X (⟨⟨i, by omega⟩, hi'⟩ : PredecessorIndex z)), ⟨_, rfl⟩, by simp, ?_⟩
    simp [restrictedEval]
  exact hle hk

theorem finite_dimensional_adjoin_last {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (w : Fin 10) (hw : w.val + 1 = z) (hfin : FiniteDimensional (baseField5 z η) ValuedField) :
    FiniteDimensional (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField := by
  set E := IntermediateField.adjoin (predecessorField z η) {η w}
  have hle : baseField5 z η ≤ E.restrictScalars ℚ := by
    rw [baseField5, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    change η i ∈ E
    by_cases hi' : i.val + 1 < z
    · exact E.algebraMap_mem (⟨η i, coordinate_mem_predecessor_field z η i hi'⟩ : predecessorField z η)
    · have : i = w := Fin.ext (by simp [lowerIndexSet] at hi; omega)
      rw [this]; exact IntermediateField.mem_adjoin_simple_self _ _
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower (baseField5 z η) (E.restrictScalars ℚ) ValuedField := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars ℚ) ValuedField :=
    Module.Finite.of_restrictScalars_finite (baseField5 z η) _ ValuedField
  exact h2


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem irreducible_root_valuation_relation {ValuedField : Type} [Field ValuedField] [CharZero ValuedField] (z : ℕ) (η : Fin 10 → ValuedField)
    (w : Fin 10) (hw : w.val + 1 = z)
    (hAI : AlgebraicIndependent ℚ (fun i : IsIrreducibleClosed z => η i.1))
    (hfin : FiniteDimensional (baseField5 z η) ValuedField)
    (P : (MvPolynomial (IsIrreducibleClosed z) ℤ)[X]) (hP : Irreducible P) (hdeg : 1 ≤ P.natDegree) (φ : ValuedField)
    (hφ : (P.map (restrictedEval z η).toRingHom).eval φ = 0) (N : MvPolynomial (IsIrreducibleClosed z) ℤ)
    (hN : ∀ (v : AddValuation ValuedField (WithTop ℤ)) (π : ValuedField),
      CyclicIsogenyBounds.G.IsAdaptedValuation (κ := predecessorField z η) (η w) v π → 0 < v (restrictedEval z η N) → 0 ≤ v φ) :
    HasEliminatingCombination z (MvPolynomial.rename Subtype.val N)
      (MvPolynomial.rename Subtype.val P.leadingCoeff) := by
  classical
  let ι : MvPolynomial (IsIrreducibleClosed z) ℤ →+* Algebra.adjoin (predecessorField z η) {η w} :=
    (restrictedEval z η).toRingHom.codRestrict _ (coordinate_eval_mem_adjoin_last z η w hw)
  have hCoeIota : ∀ x, ((ι x : Algebra.adjoin (predecessorField z η) {η w}) : ValuedField) = restrictedEval z η x := fun x => rfl
  have hι : Function.Injective ι := fun a b h =>
    coordinate_eval_injective z η hAI (by rw [← hCoeIota, ← hCoeIota, h])
  have hUnit : ∀ d ∈ (scaledOrbitSet z).toSubmonoid, d ≠ 0 → IsUnit (ι d) := by
    intro d hd hPowDvdPow
    have hmem := predecessor_eval_mem_field z η d hd
    let k : predecessorField z η := ⟨restrictedEval z η d, hmem⟩
    have hk : k ≠ 0 := fun h => hPowDvdPow (coordinate_eval_injective z η hAI (by
      rw [map_zero]; exact congrArg Subtype.val h))
    refine isUnit_iff_exists_inv.2 ⟨algebraMap (predecessorField z η) _ k⁻¹, ?_⟩
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hCoeIota, Subalgebra.coe_algebraMap, Subalgebra.coe_one]
    have e : restrictedEval z η d = algebraMap (predecessorField z η) ValuedField k := rfl
    rw [e, ← map_mul, mul_inv_cancel₀ hk, map_one]
  have hlift : ∀ a : Algebra.adjoin (predecessorField z η) {η w},
      ∃ d ∈ (scaledOrbitSet z).toSubmonoid, d ≠ 0 ∧ ∃ x, ι x = ι d * a := by
    have key : ∀ p : Polynomial (predecessorField z η), ∃ d ∈ scaledOrbitSet z, d ≠ 0 ∧ ∃ x,
        restrictedEval z η x = restrictedEval z η d * Polynomial.aeval (η w) p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add f g hf hg =>
        obtain ⟨d1, hDenOneMem, hasDerivAt_weighted_term, x1, hx1⟩ := hf
        obtain ⟨d2, hDenTwoMem, hDistLe5, scaled_C_zero_add_beta_le_C_zero_aux, hx2⟩ := hg
        refine ⟨d1 * d2, (scaledOrbitSet z).mul_mem hDenOneMem hDenTwoMem, mul_ne_zero hasDerivAt_weighted_term hDistLe5, x1 * d2 + scaled_C_zero_add_beta_le_C_zero_aux * d1, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, hx1, hx2, map_add]; ring
      | monomial n k =>
        obtain ⟨d, hd, x, hx, hPowDvdPow, h⟩ := exists_predecessor_fraction z η k k.2
        refine ⟨d, hd, fun h0 => hPowDvdPow (by rw [h0, map_zero]),
          x * MvPolynomial.X ⟨w, by omega⟩ ^ n, ?_⟩
        rw [map_mul, map_pow, h, Polynomial.aeval_monomial]
        simp only [restrictedEval, MvPolynomial.aeval_X]
        rw [IntermediateField.algebraMap_apply]
        ring
    rintro ⟨a, ha⟩
    have ha' := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, hp⟩ := ha'
    obtain ⟨d, hd, hPowDvdPow, x, hx⟩ := key p
    refine ⟨d, hd, hPowDvdPow, x, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, hCoeIota, hCoeIota, hx]
    exact congrArg _ hp
  have hK := finite_dimensional_adjoin_last z η w hw hfin
  have hφ' : Polynomial.aeval φ (P.map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    rw [Polynomial.eval_map] at hφ
    exact hφ
  obtain ⟨x, y, d, hdMem, hPowDvdPow, hxy⟩ := root_valuation_relation_of_lifts hK _ rfl ι hι (scaledOrbitSet z).toSubmonoid hUnit
    hlift P hP hdeg φ hφ' N (fun v π hvMem hPi => hN v π hvMem hPi)
  have hVarsSub : ∀ p : MvPolynomial (IsIrreducibleClosed z) ℤ, (MvPolynomial.rename Subtype.val p).vars ⊆ lowerIndexFinset z := by
    intro p i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ p hi)
    simp [lowerIndexFinset, j.2]
  refine ⟨MvPolynomial.rename Subtype.val x, MvPolynomial.rename Subtype.val y, hVarsSub x, hVarsSub y, ?_, ?_⟩
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    exact fun h => hPowDvdPow (MvPolynomial.rename_injective _ Subtype.val_injective (by rw [h, map_zero]))
  · rw [← map_mul, ← map_mul, ← map_add, hxy]
    have hd' : d ∈ (MvPolynomial.rename (R := ℤ) (Subtype.val : PredecessorIndex z → IsIrreducibleClosed z)).range := hdMem
    obtain ⟨d', rfl⟩ := hd'
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename _ d' hi)
    simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    have := j.2; omega

end CyclicIsogenyBounds.X.HomogeneousRatioRelation
