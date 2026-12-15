/- Reading edition
Constructs valuation centres and a model with nonzero coordinates, then uses the stated
comparison hypotheses to transfer general type to the search condition.
-/

import P.Arithmetic.P.ProjectiveHeightReductionCriteria
import P.Vojta.B.BombieriLangReductionAssembly

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open HeightTransfer2 V.SchemeSetting2

section orthogonalCore

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def valuationCenter (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem local_ring_at_centre_subset (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    localizationSet A (valuationCenter A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have hValBound12 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at hValBound12
  exact (O.valuation_le_one_iff _).1 hValBound12

end orthogonalCore

variable {M : ℕ} (X : ImportedHeightTransferSite M)

open Classical in
def nonzeroCoordinateModel : ImportedModel ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  auxProof := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem general_type_search_reduction_holds : generalTypeSearchReduction := by
  intro hFirstStep hWeight3 hEstimates M X hG4
  have hT : HasTrdeg2 ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine hEstimates.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, hIndependence, hω⟩ := hG4
  obtain ⟨J, A, hA, hcov⟩ := hFirstStep ℚ X.K X.n hT ⟨nonzeroCoordinateModel X⟩
  refine ⟨hT, m, ω, hIndependence, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact is_regular_on_mono (local_ring_at_centre_subset (A j) O fun a => hj a a.2)
    (hWeight3 ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end ArithmeticCore.ProjectiveHeights2
