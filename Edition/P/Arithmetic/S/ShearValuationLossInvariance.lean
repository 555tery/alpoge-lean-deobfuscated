/- Reading edition
Combines the shear evaluation identity with invariance of the maximum coordinate valuation
to deduce preservation of normalized valuation loss.
-/

import P.Arithmetic.B.BinaryFormHeightAndShearStatements

noncomputable section
namespace ArithmeticCore.Gadget
open MvPolynomial NumberField IsDedekindDomain

namespace ShearLossFromIdentities

variable {F : Type} [Field F] [NumberField F]

theorem valuation_add_nat_mul_le_max (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    v.intValuation (x + j * y) ≤ max (v.intValuation x) (v.intValuation y) := by
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul]
  exact mul_le_of_le_one_left' (v.intValuation_le_one _)

theorem max_valuation_shear_eq (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (x y : 𝓞 F) :
    max (v.intValuation (x + j * y)) (v.intValuation y) = max (v.intValuation x) (v.intValuation y) := by
  refine le_antisymm (max_le (valuation_add_nat_mul_le_max v j x y) (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
  have h := valuation_add_nat_mul_le_max v j (x + j * y) (-y)
  rw [Valuation.map_neg] at h
  simpa using h

end ShearLossFromIdentities

open ShearLossFromIdentities in
theorem loss_shear_of_shear_identities : ShearLossFromIdentities := by
  intro hS F _ _ q G j x y
  have hPair := (hS (𝓞 F) (j : 𝓞 F) G).2.1 x y
  unfold normalizedValuationLoss
  simp only [hPair, max_valuation_shear_eq]

end ArithmeticCore.Gadget
