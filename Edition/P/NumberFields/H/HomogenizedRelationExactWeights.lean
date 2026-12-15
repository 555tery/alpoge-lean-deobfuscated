/- Reading edition
Shows Witt coefficients of homogenized relations have bounded grading and lie in the
exact-weight submodule of weight E·pʲ.
-/

import P.NumberFields.W.WittHomogenizationTransferStatements
import P.Arithmetic.W.WeightedGradingOfWittRelations

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PositivelyHomogeneous
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.E.PositivelyHomogeneous.Auxiliary40

namespace HomogenizedRelationExactWeights

theorem constant_witt_slot_degree_bound {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) :
    WittAuxiliary.HasWittDegreeBound (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ) 0 m
      (WittVector.map (C : PrimeCoordinates.PrimeFieldClosure p →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ArithmeticCore.E.PositivelyHomogeneous.ExtendedIndex2 ι Unit s => n)) c) := by
  have hk : ∀ x : PrimeCoordinates.PrimeFieldClosure p, algebraMap (PrimeCoordinates.PrimeFieldClosure p) (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
      (fun _ : ArithmeticCore.E.PositivelyHomogeneous.ExtendedIndex2 ι Unit s => n)) x ∈
      (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact WittAuxiliary.HasWittDegreeBound.constantLift hk c

end HomogenizedRelationExactWeights

open HomogenizedRelationExactWeights in
theorem homogenized_relation_coeff_weight : HomogenizedRelationExactWeights := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply mem_scaledWeightExact_of_grading
  have key : WittAuxiliary.HasWittDegreeBound (slotGradingFiltration (ι := ι) (φ := Unit) (s := s) p (PrimeCoordinates.PrimeFieldClosure p) n k τ) (E i : ℤ) j
      (wittRelationFamily4 p n (extendedRelationPolys (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittRelationFamily4, extendedRelationPolys, weightedHomogenize2]
    rw [← coe_eval₂Hom, map_sum]
    refine WittAuxiliary.HasWittDegreeBound.sum2 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((constant_witt_slot_degree_bound p n k τ j _).mul (has_witt_degree_bound_prod_pow2 _ _ _ (fun v => (ArithmeticCore.E.PositivelyHomogeneous.extendedWeightNat n k τ v : ℤ))
      fun v _ => has_witt_degree_bound_witt_variables2 p _ n k τ v j)).of_eq2 ?_
    rw [zero_add, sum_support_mul_eq_weight, weight_extended_le_of_le (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end ArithmeticCore.NumberFields.PositivelyHomogeneous
