/- Reading edition
Combines marked height base change and polar form bounds to obtain a pointed differential
height estimate with the additive constant increased by 4r.
-/

import P.GeometricBounds.D.DifferentialHeightReductionFramework

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.LocalGermData

private theorem polar_forms_le_mono {F : Type} [Field F] [NumberField F] {n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h h' : ℝ} (hh : PolarFormsLe2 m χ h) (hle : h ≤ h') : PolarFormsLe2 m χ h' :=
  fun η θ hη hθ hfin => (hh η θ hη hθ hfin).trans hle

theorem pointed_differential_of_polar_bounds : PointedDifferentialFromPolarBounds := by
  intro hBase2 hConstruction7 g n r ε B hg hAssume F E _ _ _ _ _ hr A χ S hA hχ hS
  obtain ⟨hChiSpec5, χ', hAgreement, hHeightBound4⟩ := hBase2 F E g n A χ ⟨hA.2.1, hA.2.2⟩
  refine ⟨χ', hAgreement, fun m hm => ?_⟩
  refine polar_forms_le_mono (hConstruction7 E g n m (extend2 A E) χ' _ hg hm hChiSpec5 (hHeightBound4 _ (hAssume F hr A χ S hA hχ hS))) ?_
  have hr' : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hr
  have hFinrank2 : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm
  have h0 : 0 ≤ (m : ℝ) * finrank F E := by positivity
  rw [hFinrank2]
  nlinarith [mul_le_mul_of_nonneg_left hr' h0]

end ArithmeticCore.MilnorWood2.StepBounds.LocalGermData
