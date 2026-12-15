/- Reading edition
Shows that the designated renaming sends each tagged basis coordinate form to its
corresponding member of a nondegenerate family.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (LevelVector LinearGroup basisVector)

theorem rename_tagged_basis_coord : TaggedCoordinateRenaming := by
  intro p _ _ m A _ _ Z hZSpec
  have names : PrimeCoordinates.Uniform2 fun ω k =>
      coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m) ω :=
    PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding (Function.Embedding.refl ℕ) (1 :
        LinearGroup p m) (positiveIndex A)
  obtain ⟨g, hg⟩ := PrimeCoordinates.conj' names.1 hZSpec.1 (PrimeCoordinates.Locality.same_law_of_nondegenerate names hZSpec)
  have ex : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ) (basisVector
      (positiveIndex A k) : LevelVector p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold chooseBasisRenaming
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end ArithmeticCore.NumberFields.AuxiliaryEstimates
