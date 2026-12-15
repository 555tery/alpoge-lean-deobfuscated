/- Reading edition
The Galois product norm on F ⊗ M applied to 1 ⊗ y equals the image of the field norm of y
from M down to K.
-/

import Mathlib
import P.Analytic.T.TensorProductArithmeticNorm
import P.Analytic.T.TensorArithmeticActionLaws

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem normFromZero_one_tmul [FiniteDimensional K M] [IsGalois K M] (y : M) :
    norm2 K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, act2 K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [act2, Algebra.TensorProduct.includeRight_apply]
  unfold norm2
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
