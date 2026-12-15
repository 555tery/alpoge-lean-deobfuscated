/- Reading edition
Builds a weighted homogeneous filtration on Witt coordinate polynomials, shows Witt
variables, integer constants and weighted products respect it, and concludes the
homogeneous Witt relation coefficients lie in exact scaled weight pieces.
-/

import P.Arithmetic.W.WittHomogenizationTransferConditions

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.E.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace Auxiliary40

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def wittCoordWeight4 (v : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n)) : ℤ := ((extendedWeightNat n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def slotGradingFiltration : WittAuxiliary.Filtration2 (CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (wittCoordWeight4 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : CoordPolynomial K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem weight_slotCoord_eq_scaled (a : WittMultiIndex (fun _ : ExtendedIndex2 ι φ s => n)) :
    Finsupp.weight (wittCoordWeight4 p n k τ) a = (scaledCoordWeight p n k τ a : ℤ) := by
  rw [scaledCoordWeight, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [wittCoordWeight4]

theorem mem_scaledWeightExact_of_grading {F : CoordPolynomial K (fun _ : ExtendedIndex2 ι φ s => n)} {N : ℕ}
    (h : F ∈ (slotGradingFiltration p K n k τ).F N) : F ∈ scaledWeightExact p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [scaledWeightExact, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [weight_slotCoord_eq_scaled] at h'
  exact_mod_cast h'

theorem has_witt_degree_bound_witt_variables2 (l : ExtendedIndex2 ι φ s) (m : ℕ) :
    WittAuxiliary.HasWittDegreeBound (slotGradingFiltration p K n k τ) (extendedWeightNat n k τ l) m (wittVariables p (fun _ : ExtendedIndex2 ι φ s => n) K l) := by
  intro j _
  simp only [wittVariables, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (wittCoordWeight4 p n k τ) (⟨(l, j), h⟩ : CoordIndex (fun _ : ExtendedIndex2 ι φ s => n)) using 1
    simp [wittCoordWeight4]
  · exact zero_mem _

theorem weight_extended_le_of_le (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (ackermannBound2 n k τ) a ≤ E) :
    Finsupp.weight (extendedWeightNat (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (pairGradingTwist : ExtendedIndex2 ι φ s) (E - Finsupp.weight (ackermannBound2 n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • ackermannBound2 n k τ l) + (E - Finsupp.weight (ackermannBound2 n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem sum_support_mul_eq_weight (S : ExtendedIndex2 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (extendedWeightNat n k τ v : ℤ) = (Finsupp.weight (extendedWeightNat n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

theorem has_witt_degree_bound_int_cast5 (c : ℤ) : WittAuxiliary.HasWittDegreeBound Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact WittAuxiliary.HasWittDegreeBound.topPath
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add WittAuxiliary.HasWittDegreeBound.one2)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittAuxiliary.HasWittDegreeBound.one2.neg2

theorem has_witt_degree_bound_prod_pow2 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittAuxiliary.HasWittDegreeBound Φ (γ v) m (f v)) :
    WittAuxiliary.HasWittDegreeBound Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittAuxiliary.HasWittDegreeBound.one2
  | insert v t hWitness ih =>
    rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end Auxiliary40

open Auxiliary40 in
theorem homogeneous_witt_relation_coeffs : homogeneousWittRelationCoefficients := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply mem_scaledWeightExact_of_grading
  have key : WittAuxiliary.HasWittDegreeBound (slotGradingFiltration (ι := ι) (φ := φ) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ)
      (weightedDegree2 (ackermannBound2 n k τ) (ρ i) : ℤ) j (relationWittFamily (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [relationWittFamily, relationPolys, hom]
    rw [map_sum]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
    have hwt : Finsupp.weight (ackermannBound2 n k τ) a ≤ weightedDegree2 (ackermannBound2 n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (ackermannBound2 n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (has_witt_degree_bound_int_cast5 _ |>.mul (has_witt_degree_bound_prod_pow2 _ _ _ (fun v => (extendedWeightNat n k τ v : ℤ))
      fun v _ => has_witt_degree_bound_witt_variables2 p _ n k τ v j)).of_eq2 ?_
    rw [zero_add, sum_support_mul_eq_weight, weight_extended_le_of_le (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end ArithmeticCore.E.PositivelyHomogeneous
