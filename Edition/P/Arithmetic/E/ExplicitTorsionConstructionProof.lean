/- Reading edition
Derives the explicit torsion coordinate construction with constant 20(|μ|+1), using that a
lifted growth function dominates 20(n+1).
-/

import P.Arithmetic.E.ExplicitEstimateTransfers
import P.Vojta.G.GrowthIterationAndJumpClosure

noncomputable section
namespace ArithmeticCore.ExtendedVars.Arithmetic7
open ArithmeticCore.NumberFields.Constants2

namespace TorsionConstructionExplicit

private theorem linear_le_of_lift {G G' : ℕ → ℕ} (hL : ArithmeticCore.V.Vojta.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.add_le_iterate 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.thousand_le_iterate n)
  exact hL.le (hG.val_prod_le_add h₂ h₁) (by norm_num)

end TorsionConstructionExplicit

theorem torsion_construction_explicit_holds : TorsionConstructionExplicit := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast TorsionConstructionExplicit.linear_le_of_lift hL (Fintype.card μ)

end ArithmeticCore.ExtendedVars.Arithmetic7
