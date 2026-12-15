/- Reading edition
Proves that the coefficient height of a polynomial family mapped into a finite extension
equals the extension degree times its original coefficient height.
-/

import P.Arithmetic.L.LogarithmicTangentHeightStatements
import P.Arithmetic.H.HeightUnderBaseExtension

noncomputable section
namespace ArithmeticCore.EffectiveHeights.reductionToHeightBound
open NumberField MvPolynomial

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

theorem coeff_height_map_algebraMap {ι τ : Type} [Finite ι] (f : ι → MvPolynomial τ k) :
    WeightedCopyFamily.coeffHeight2 (fun i => map (algebraMap k F) (f i)) =
      Module.finrank k F * WeightedCopyFamily.coeffHeight2 f := by
  have hinj : Function.Injective (algebraMap k F) := (algebraMap k F).injective
  let e : (Σ i, (map (algebraMap k F) (f i)).support) ≃ Σ i, (f i).support :=
    Equiv.sigmaCongrRight fun i =>
      Equiv.subtypeEquivRight fun m => by rw [support_map_of_injective _ hinj]
  have h : (fun p : Σ i, (map (algebraMap k F) (f i)).support =>
      (map (algebraMap k F) (f p.1)).coeff p.2) =
      (fun p : Σ i, (f i).support => algebraMap k F ((f p.1).coeff p.2)) ∘ e := by
    ext ⟨i, m⟩
    simp only [Function.comp_apply, coeff_map]
    rfl
  rw [WeightedCopyFamily.coeffHeight2, WeightedCopyFamily.coeffHeight2, h, Height.logHeight_comp_equiv, log_height_algebra_map]

end ArithmeticCore.EffectiveHeights.reductionToHeightBound
