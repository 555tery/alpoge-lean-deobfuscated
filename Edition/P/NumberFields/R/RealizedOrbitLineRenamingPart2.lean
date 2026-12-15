/- Reading edition
Uses composition and inversion of finite renamings to transfer orbit line renaming
compatibility to lines mapped into the ambient dimension theory.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart2
import P.NumberFields.P.PrimePowerFiltrationApproximationPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
    AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace RealizedLineRenamingReduction

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) := by
  rfl

theorem rename_inv_rename {Γ : Type} (a : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 a⁻¹ (rename2 a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end RealizedLineRenamingReduction

open RealizedLineRenamingReduction in
theorem realized_line_renaming_of_compat : RealizedLineRenamingReduction := by
  intro hProdAux p _ _ W _ D S U lam m hU hUI hValid R h h' g v j hNz hvu hj hg0 hgh hRename
  have key := hProdAux filtration_approximation_laws p W D S U lam m hU hUI hValid (Function.Embedding.refl
      ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hNz hvu hj hg0 hgh (fun l hl => by rw [rename_mul, hRename l hl, rename_inv_rename])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ArithmeticCore.NumberFields.AuxiliaryEstimates
