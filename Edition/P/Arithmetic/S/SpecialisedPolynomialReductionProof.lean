/- Reading edition
Combines local estimates, truncated counting, kernel bounds and pair minor bounds to prove
the tower height bound for specialised polynomials.
-/

import P.Arithmetic.S.SpecialisedPolynomialTowerEstimates
import P.Arithmetic.H.HeightRecursionArithmetic
import P.Arithmetic.P.PeriodRepresentationHeightBound

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses SpecialisedTowerEstimates

theorem specialised_polynomial_reduction_holds : SpecialisedPolynomialReduction := by
  intro hSL hFAux hsum hCount hStepTrans hStepKM hDualAux hSumAux10 hFamilyAux18 hEstimateAux10 hControlAux
      hFinalAux7 g P T m k N f 𝒞 p s hDual hBControl h𝒞 _ hps
    F _ _ y hy
  obtain ⟨hBase, -, hStep⟩ := hFAux (g + 1)
  obtain ⟨-, -, -, hChain⟩ := hStep (baseGrowth (g + 1)) hBase
  have hKM := hStepKM (g + 1) _ _ (hChain 0 _ fun _ => le_rfl)
  have h12 := hChain 1 _ fun _ => le_rfl
  have hTrans := hStepTrans (g + 1) _ _ h12
  have h23 := hChain 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨hLeft, hMid, hRight, hC⟩ := base_growth_iterate_and_tower_bounds hFAux hm
  exact exceptional_or_period_height_bound hsum hCount (hSumAux10 (g + 1) _ _ h23 hTrans (hDualAux (g + 1) _ _ h12 hKM))
    (hFamilyAux18 (g + 1) _ _ h23 hTrans) (hEstimateAux10 _ (g + 1) _ _ h23 hTrans
        (hControlAux hSL _ hFinalAux7)) hDual hBControl h𝒞 hps F hy
    (by have := hBControl.1; omega) hLeft hMid hRight (auxiliary_bound_nonneg hSL F _) fun R hR =>
        weighted_heightRecursion_le hSL F (hC R hR)

end ArithmeticCore.PointBounds2
