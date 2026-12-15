/- Reading edition
Defines the arithmetic action of field automorphisms on a scalar extension and its units,
together with the product of all conjugates.
-/

import Mathlib

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

variable (K M F : Type*) [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

noncomputable def act2 (τ : M ≃ₐ[K] M) : F ⊗[K] M →ₐ[F] F ⊗[K] M :=
  Algebra.TensorProduct.map (AlgHom.id F F) τ.toAlgHom

noncomputable def arithmeticActionUnits (τ : M ≃ₐ[K] M) : (F ⊗[K] M)ˣ →* (F ⊗[K] M)ˣ :=
  Units.map (act2 K M F τ).toMonoidHom

noncomputable def norm2 [FiniteDimensional K M] (x : F ⊗[K] M) : F ⊗[K] M :=
  ∏ τ : M ≃ₐ[K] M, act2 K M F τ x

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
