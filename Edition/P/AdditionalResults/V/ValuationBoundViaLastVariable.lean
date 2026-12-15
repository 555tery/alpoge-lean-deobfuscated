/- Reading edition
Specializes integer polynomials to univariate polynomials in the last base coordinate over
the predecessor field, then derives an algebraic relation over the base and a valuation
upper bound for nonzero values.
-/

import Mathlib
import P.AdditionalResults.E.EliminationFrameworkDefinitions
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds
import P.AdditionalResults.V.ValuationsOnTranscendentalExtensions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.E

namespace AuxPolynomials

open MvPolynomial CyclicIsogenyBounds.G

section AuxiliaryBounds10

variable {ValuedField : Type} [Field ValuedField] [CharZero ValuedField]

theorem charZero_predecessorField (z : ℕ) (η : Fin 10 → ValuedField) : CharZero (predecessorField z η) := inferInstance

noncomputable def specializeToLine (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) :
    Fin 10 → Polynomial (predecessorField z η) := fun i =>
  if i = w then Polynomial.X else
    if h : i.val + 1 < z then
      Polynomial.C ⟨η i, IntermediateField.subset_adjoin _ _ ⟨i, h, rfl⟩⟩ else 0

theorem natDegree_specialize_entry_le (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (i : Fin 10) :
    (specializeToLine z η w i).natDegree ≤ 1 := by
  unfold specializeToLine
  split_ifs <;> simp

theorem aeval_specialize_eq (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (hw : w.val + 1 = z)
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ lowerIndexFinset z) :
    Polynomial.aeval (η w) (aeval (specializeToLine z η w) b) = aeval η b := by
  have := hom_congr_vars (f₁ := (Polynomial.aeval (η w)).toRingHom.comp
      (aeval (specializeToLine z η w)).toRingHom) (f₂ := (aeval η).toRingHom) (p₁ := b) (p₂ := b)
    (RingHom.ext_int _ _) ?_ rfl
  · simpa using this
  · intro i hi _
    have hi' : i.val < z := by
      have := hb hi
      simpa [lowerIndexFinset] using this
    simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
      aeval_X]
    unfold specializeToLine
    by_cases hIEq4 : i = w
    · subst hIEq4; simp
    · rw [if_neg hIEq4, dif_pos (by
        have : i.val ≠ w.val := fun h => hIEq4 (Fin.ext h)
        omega)]
      simp

theorem natDegree_aeval_specialize_le (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10)
    (b : MvPolynomial (Fin 10) ℤ) :
    (aeval (specializeToLine z η w) b).natDegree ≤ b.totalDegree := by
  conv_lhs => rw [b.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial, Finsupp.prod]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  rw [show (algebraMap ℤ (Polynomial (predecessorField z η))) (b.coeff d) =
      Polynomial.C (algebraMap ℤ (predecessorField z η) (b.coeff d)) from rfl, Polynomial.natDegree_C, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  refine le_trans (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le) ?_
  refine le_trans (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left (d i) (natDegree_specialize_entry_le z η w i)) ?_
  simp only [mul_one]
  exact le_totalDegree hd

theorem aeval_ne_zero_of_algebraicIndependent6 (z : ℕ) (η : Fin 10 → ValuedField)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1))
    (b : MvPolynomial (Fin 10) ℤ) (hb : b.vars ⊆ lowerIndexFinset z) (hBNe6 : b ≠ 0) : aeval η b ≠ 0 := by
  obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b
    (Subtype.val : {i : Fin 10 // i.val < z} → Fin 10) Subtype.val_injective (by
      intro i hi
      have := hb hi
      simp only [lowerIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨i, this⟩, rfl⟩)
  rw [aeval_rename, ← aeval_map_algebraMap ℚ]
  intro h0
  have h1 : MvPolynomial.map (algebraMap ℤ ℚ) b' = 0 := by
    apply hind
    rw [map_zero]
    exact h0
  have h2 : b' = 0 := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [h1, map_zero]
  exact hBNe6 (by rw [h2, map_zero])

theorem transcendental_last_base (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (hw : w.val + 1 = z)
    (hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η i.1)) :
    Transcendental (predecessorField z η) (η w) := by
  have h := hind.transcendental_adjoin (s := {i | i.1.val + 1 < z}) (i := ⟨w, by omega⟩)
    (by simp [hw])
  have hImage : ((fun i : {i : Fin 10 // i.val < z} => η i.1) '' {i | i.1.val + 1 < z}) =
      η '' {i : Fin 10 | i.val + 1 < z} := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.1, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by simp at hi; omega⟩, hi, rfl⟩
  rw [hImage] at h
  exact (IntermediateField.transcendental_adjoin_iff).mpr h

theorem adjoin_last_restrict_eq_baseField (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (hw : w.val + 1 = z) :
    (IntermediateField.adjoin (predecessorField z η) {η w}).restrictScalars ℚ = baseField5 z η := by
  unfold predecessorField
  refine (IntermediateField.adjoin_adjoin_left (F := ℚ) (S := η '' {i : Fin 10 | i.val + 1 < z}) {η w}).trans ?_
  unfold baseField5
  congr 1
  ext y
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, lowerIndexSet]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨w, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i.val + 1 < z
    · exact Or.inl ⟨i, h, rfl⟩
    · right
      have : i = w := Fin.ext (by omega)
      rw [this]

theorem finrank_adjoin_last_eq (z : ℕ) (η : Fin 10 → ValuedField) (w : Fin 10) (hw : w.val + 1 = z) :
    Module.finrank (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField =
      Module.finrank (baseField5 z η) ValuedField := by
  rw [← adjoin_last_restrict_eq_baseField z η w hw]
  rfl

end AuxiliaryBounds10

end AuxPolynomials


open MvPolynomial CyclicIsogenyBounds.G AuxPolynomials in
theorem algebraic_relation_of_elimination (h5 : IntegralEliminationExists) : AlgebraicRelationOverBase := by
  classical
  intro F _ _ ValuedField _ _ z δ γ β ξ m η v hz hδ hγ hβ hSize24 hgen hGenBound4 hGen hXNe3
  obtain ⟨b, ⟨hb0, hi1⟩, hb, A, -, hrel⟩ := h5 z δ γ β m 1 v hz hδ hγ hβ hSize24 (by simp) hGenBound4
    (le_trans Bounds20.coeff_norm_one_le2 (Nat.one_le_two_pow)) hGen
  have hex : ∃ n, ∃ h : n < eliminationOrder δ + 1, b ⟨n, h⟩ ≠ 0 := ⟨hb0, hb0.2, hi1⟩
  obtain ⟨hFindLt, hFind⟩ := Nat.find_spec hex
  have hBelow : ∀ n (h : n < eliminationOrder δ + 1), n < Nat.find hex → b ⟨n, h⟩ = 0 := fun n h hn => by
    by_contra hc
    exact Nat.find_min hex hn ⟨h, hc⟩
  let bN : ℕ → MvPolynomial (Fin 10) ℤ := fun n => if h : n < eliminationOrder δ + 1 then b ⟨n, h⟩ else 0
  let x := aeval η v
  let c : ℕ → ValuedField := fun n => aeval η (bN n)
  refine ⟨fun i => bN (i.val + Nat.find hex), ?_, ?_, ?_⟩
  · simp only [bN, Fin.val_zero, zero_add, dif_pos hFindLt]
    exact hFind
  · intro i
    by_cases h : i.val + Nat.find hex < eliminationOrder δ + 1
    · simp only [bN, dif_pos h]; exact hb _
    · simp only [bN, dif_neg h]
      refine ⟨by simp, by simp, fun mon => by simp⟩
  · have hS : ∑ n ∈ Finset.range (eliminationOrder δ + 1), c n * x ^ n = 0 := by
      have h1 := congrArg (aeval η) hrel
      rw [map_sum, map_sum] at h1
      simp only [map_mul, map_pow, one_pow, mul_one] at h1
      have hR : ∑ j ∈ upperIndices z, aeval η (A j) * aeval η (m j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [hgen.2.2.2.1 j (Finset.mem_filter.mp hj).2, mul_zero])
      rw [hR] at h1
      rw [← h1, ← Fin.sum_univ_eq_sum_range (fun n => c n * x ^ n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, bN, x, dif_pos i.2, Fin.eta]
    have hLowSum : ∑ n ∈ Finset.range (Nat.find hex), c n * x ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hn' := Finset.mem_range.mp hn
        simp only [c, bN, dif_pos (show n < eliminationOrder δ + 1 by omega), hBelow n (by omega) hn', map_zero,
          zero_mul]
    have hHighSum : ∑ n ∈ Finset.range (Nat.find hex),
        c (eliminationOrder δ + 1 + n) * x ^ (eliminationOrder δ + 1 + n) = 0 :=
      Finset.sum_eq_zero fun n _ => by
        simp only [c, bN, dif_neg (show ¬ (eliminationOrder δ + 1 + n < eliminationOrder δ + 1) by omega), map_zero,
          zero_mul]
    have s1 := Finset.sum_range_add (fun n => c n * x ^ n) (Nat.find hex) (eliminationOrder δ + 1)
    have s2 := Finset.sum_range_add (fun n => c n * x ^ n) (eliminationOrder δ + 1) (Nat.find hex)
    rw [add_comm (Nat.find hex) (eliminationOrder δ + 1)] at s1
    have hT : ∑ n ∈ Finset.range (eliminationOrder δ + 1),
        c (Nat.find hex + n) * x ^ (Nat.find hex + n) = 0 := by
      linear_combination s2 - s1 - hLowSum + hS + hHighSum
    have hFactor : x ^ Nat.find hex *
        ∑ n ∈ Finset.range (eliminationOrder δ + 1), c (n + Nat.find hex) * x ^ n = 0 := by
      rw [Finset.mul_sum, ← hT]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [add_comm (Nat.find hex) n, pow_add]
      ring
    have hZero := (mul_eq_zero.mp hFactor).resolve_left (pow_ne_zero _ hXNe3)
    rw [← hZero, ← Fin.sum_univ_eq_sum_range (fun n => c (n + Nat.find hex) * x ^ n)]

open MvPolynomial CyclicIsogenyBounds.G AuxPolynomials in
theorem valuation_bound_of_relation (h5 : AlgebraicRelationOverBase) : ValuationUpperBound := by
  classical
  intro F _ _ ValuedField _ _ z δ γ ξ m η v w hw hδ hγ hSize24 hgen hGenBound4 hXNe3 nu π hPi
  have hz : z ≤ 10 := by have := w.2; omega
  obtain ⟨b, hBNe6, hb, hsum⟩ := h5 F ValuedField z δ γ (mvPolynomialCoeffNorm v + 1) ξ m η v hz hδ hγ (by omega) hSize24 hgen
    hGenBound4 (le_of_lt (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))) hXNe3
  set x := aeval η v with hx
  by_cases hneg : nu x ≤ 0
  · exact le_trans hneg (by exact_mod_cast (Nat.zero_le _))
  have hpos : 0 ≤ nu x := le_of_lt (not_le.mp hneg)
  have : CharZero (predecessorField z η) := charZero_predecessorField z η
  have hRep := transcendental_last_base z η w hw hgen.2.1
  have hfr := finrank_adjoin_last_eq z η w hw
  have : FiniteDimensional (IntermediateField.adjoin (predecessorField z η) {η w}) ValuedField := by
    have := hgen.2.2.2.2.1
    exact Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hrep : ∀ i, Polynomial.aeval (η w) (aeval (specializeToLine z η w) (b i)) = aeval η (b i) :=
    fun i => aeval_specialize_eq z η w hw (b i) (hb i).1
  have hA : nu x ≤ nu (aeval η (b 0)) := by
    rw [Fin.sum_univ_succ] at hsum
    have h0 : aeval η (b 0) = -∑ i : Fin (eliminationOrder δ), aeval η (b i.succ) * x ^ (i.succ : ℕ) := by
      rw [eq_neg_iff_add_eq_zero, ← hsum]
      simp
    rw [h0, nu.map_neg]
    refine nu.map_le_sum fun i _ => ?_
    rw [nu.map_mul, nu.map_pow, ← hrep]
    refine le_trans ?_ (le_add_of_nonneg_left (valuation_aeval_nonneg hPi _))
    rw [Fin.val_succ, succ_nsmul]
    exact le_add_of_nonneg_left (nsmul_nonneg hpos _)
  have hEvalNe : aeval η (b 0) ≠ 0 := aeval_ne_zero_of_algebraicIndependent6 z η hgen.2.1 (b 0) (hb 0).1 hBNe6
  have hRepNe : aeval (specializeToLine z η w) (b 0) ≠ 0 := by
    intro h; apply hEvalNe; rw [← hrep, h, map_zero]
  have hB := valuation_le_finrank hRep hPi _ hRepNe
  rw [hrep] at hB
  refine le_trans hA (le_trans hB ?_)
  rw [WithTop.coe_le_coe, Nat.cast_le, hfr]
  have hd : (aeval (specializeToLine z η w) (b 0)).natDegree ≤ δ ^ 14 * γ :=
    le_trans (natDegree_aeval_specialize_le z η w _) (hb 0).2.1
  have hr : Module.finrank (baseField5 z η) ValuedField ≤ δ ^ 10 := hgen.2.2.2.2.2.1
  calc (aeval (specializeToLine z η w) (b 0)).natDegree * Module.finrank (baseField5 z η) ValuedField
      ≤ δ ^ 14 * γ * δ ^ 10 := Nat.mul_le_mul hd hr
    _ = δ ^ 24 * γ := by ring

end CyclicIsogenyBounds.E
