/- Reading edition
Combines finite place matrix integrality criteria, mixed embedding estimates, and lattice
bounds to establish the logarithmic sum bound for successive minima.
-/

import P.Arithmetic.L.LocalIndexAndMinorReductions
import P.Arithmetic.P.PartialMinimaBoundsFromInitialColumns
import P.Arithmetic.N.NonzeroMinorFromInjectivity
import P.Arithmetic.A.ArchimedeanSizeProperties
import P.Arithmetic.U.UniformDenominatorsForAdmissibleVectors
import P.Arithmetic.A.AdmissibleSetsAreSubgroups
import P.Arithmetic.I.InitialColumnsRealizeSuccessiveMinima
import P.Arithmetic.M.MaximalMinorRowExpansion
import P.Arithmetic.M.MixedEmbeddingMatrixBounds
import P.Arithmetic.I.IntegralLatticeCovolumeIndexBound
import P.Arithmetic.A.AdmissibleSubgroupIndexBounds
import P.Arithmetic.Q.QuadraticDiscriminantLogarithmBound
import P.Arithmetic.L.LocalMinorCovolumeReduction
import P.Arithmetic.S.StandardMinimaFromLatticeBounds
import P.Arithmetic.M.MinimaProductFromMixedEmbedding
import P.Arithmetic.A.AdmissibleIndexBoundOnPlaceInsertion
import P.Arithmetic.F.FinitePlaceApproximation
import P.Arithmetic.S.ScalarLocalIndexFormula
import P.Arithmetic.U.UnimodularLocalIndexInvariance
import P.Arithmetic.S.ScalarBlockLocalIndexProduct
import P.Arithmetic.L.LocallyUnimodularPivotReduction
import P.Arithmetic.L.LocalIndexByBlockInductionPart2
import P.Arithmetic.S.SinglePlaceMaximalMinorReduction
import P.Arithmetic.S.SinglePlaceSquareMatrixReduction

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace minimaLogSumBoundStatement
open LocalLatticeDenominatorBound
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem mem_local_integral_preimage_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ localIntegralPreimage w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem mulVec_entry_le_one (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem single_place_index_of_local_bound : GlobalIndexBoundFromApproximation := by
  intro hA hPremise F _ _ n B w G hG hDetLe hB
  have hMemGIff : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ localIntegralVectors n w = integralVectorSubgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, hMemGIff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine is_integral_of_finite_places_le_one2 fun v => ?_
      by_cases hWitness : v = w
      · subst hWitness; exact h2 k
      · exact h1 v hWitness k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => finite_place_le_one_of_is_integral12 v (ha k)
      exact ⟨⟨mulVec_entry_le_one w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ localIntegralVectors n w = localIntegralPreimage w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((hMemGIff a).mp ha).1
      · exact mulVec_entry_le_one w B hB a ha
    · intro x hx
      choose a hDiffMem13 hSpec65 using fun k => hA F w (x k)
      have hxa : x - a ∈ localIntegralVectors n w := fun k => hDiffMem13 k
      have haG : a ∈ G := by
        refine (hMemGIff a).mpr ⟨fun r => ?_, fun v hWitness k => hSpec65 k v hWitness⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((mem_local_integral_preimage_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact mulVec_entry_le_one w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := hPremise F n w B hDetLe hB
  rw [← hcard, localPreimageIndex]
  apply le_of_eq
  change ((localIntegralVectors n w).relIndex (localIntegralPreimage w B) : ℝ) = ((integralVectorSubgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end minimaLogSumBoundStatement

theorem minima_log_sum_bound : minimaLogSumBoundStatement :=
  minima_bound_from_initial_columns initial_columns_realize_minima
    (standard_minima_bound_from_lattices archimedean_size_properties injective_matrix_has_nonzero_minor maximal_minor_row_expansion (minima_product_from_mixed_embedding mixed_embedding_matrix_bound)
      (local_minor_covolume_reduction local_lattice_denominator_bound admissible_sets_are_subgroups admissible_subgroup_index_properties
        (single_place_index_bound_of_reduction single_place_integral_approximation scalar_local_index_formula local_index_unimodular_invariance local_index_block_product
          local_unimodular_block_reduction local_index_of_block_reduction minimaLogSumBoundStatement.single_place_index_of_local_bound injective_matrix_has_nonzero_minor
          maximal_minor_row_expansion single_place_of_maximal_minor single_place_index_of_minor_bound)
        index_product_bound_on_insert mixed_embedding_covolume_bound) discriminant_log_quadratic_bound)

end ArithmeticCore.FixedDegree2
