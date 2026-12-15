/- Reading edition
Proves finite generation of the algebra obtained by adjoining coordinates and an inverse
polynomial value, then constructs specialization models for families contained therein.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

namespace StatementData.Pair

open MvPolynomial

variable (P : Pair)

def adjoinCoordinatesAndInv (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem coordinate_mem_space (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.adjoinCoordinatesAndInv g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem inv_aeval_mem_adjoin_coordinates_and_inv (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.adjoinCoordinatesAndInv g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem submodule_fg (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.adjoinCoordinatesAndInv g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [adjoinCoordinatesAndInv]

def SpecializationModel.evalChartPolynomial {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.adjoinCoordinatesAndInv g) : P.SpecializationModel f where
  A := P.adjoinCoordinatesAndInv g
  fg := P.submodule_fg g
  mapped_mem_singleton_field := P.coordinate_mem_space g
  adjoinMem := hf

end StatementData.Pair
