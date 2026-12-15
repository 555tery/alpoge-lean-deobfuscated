/- Reading edition
For a finite module over a Noetherian algebra, builds finitely many proper subspaces of a
k-subspace V. Any element of V avoiding all of them is a nonzero divisor on the module.
-/

module
public import P.AbelianHeights.A.AssociatedPrimesRegularPairs

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem exists_finite_subspaces_avoiding_associated : PrimeAvoidanceRegular := by
  intro k A M _ _ _ _ _ _ _ V hV
  classical
  refine ⟨(associatedPrimes.finite A M).toFinset.image fun P ↦ V ⊓ P.restrictScalars k, ?_, ?_⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨P, hP, rfl⟩ hle
    exact hV P hP fun x hx ↦ (hle hx).2
  · intro c hc hF
    by_contra h
    have hmem : c ∈ ⋃ P ∈ associatedPrimes A M, (P : Set A) := by
      rw [biUnion_associatedPrimes_eq_compl_regular A M]
      exact h
    obtain ⟨P, hP, hcMem⟩ := Set.mem_iUnion₂.mp hmem
    exact hF _ (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hP)) ⟨hc, hcMem⟩

end ArithmeticCore.AbelianHeights2.Growth4
