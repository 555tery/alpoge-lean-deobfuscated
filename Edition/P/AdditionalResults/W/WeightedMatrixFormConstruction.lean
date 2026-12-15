/- Reading edition
Assembles the weighted matrix form construction for subspaces of dimension at most four
and handles larger dimensions by excluding such subspaces.
-/

module
public import P.AdditionalResults.I.InterleavedRationalPrincipalParts
public import P.AdditionalResults.D.DeterminantPreservingMatrixAverages
public import P.Consequences.M.ModularCorollaryAssemblyChainPart2

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.hKPow
noncomputable section

theorem weighted_matrix_form_construction : LargeGaloisImages.AuxiliaryFunctionExists := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := exists_integral_j_fourier_expansion
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := modular_polynomial_facts
  obtain ⟨hGen4, hO, -, hIndexJ, -⟩ := j_invariant_core_facts
  have : FiniteDimensional ℚ (MatrixPrincipalPartQuotient p) :=
      finite_dimensional_principal_part_quotient hW hE hG hS hIndexJ hGen4 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := exists_modular_form_with_principal_part (p :=
      p) matrix_fourier_identities exists_rational_weighted_truncation
    (exists_dual_form_of_annihilator matrix_fourier_identities hW hE hG hS hIndexJ hR hGen4 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := exists_scaled_coefficient_form h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := detPreservingGroup p); positivity, hM,
    fun U hU => averaged_matrix_form_properties h1 h2 h4 hd h hU.1⟩

end
end LargeGaloisImages.hKPow
