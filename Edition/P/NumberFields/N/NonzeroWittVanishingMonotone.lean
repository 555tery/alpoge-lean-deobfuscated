/- Reading edition
Shows that the nonzero Witt vanishing predicate is monotone in its level parameter, so
vanishing at one level persists at every larger level.
-/

import P.Vojta.R.RegularSystemWeightCut
import P.Vojta.S.SizedDerivationFrame
import P.Vojta.B.BlockSystemsAndGenericCoordinateModels
import P.NumberFields.H.HeightRecursionGrowthConditions
import P.NumberFields.E.ExplicitInequalityStatements

noncomputable section
namespace ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
open ArithmeticCore.V ArithmeticCore.NumberFields NumberField

namespace PrimeSelectionGrowthOfVanishing

theorem nonzero_witt_vanishing_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ]
    {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : nonzeroWittVanishing F ι κ n s k Q J) (hQ : Q ≤ Q₁) : nonzeroWittVanishing F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (HeightElimination.logHouse_nonneg2 _)).trans ((h2 i).1.2 a)

end PrimeSelectionGrowthOfVanishing

end ArithmeticCore.NumberFields.Constants2.ExplicitInequalities2
