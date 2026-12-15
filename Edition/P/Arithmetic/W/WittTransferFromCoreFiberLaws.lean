/- Reading edition
Combines generic fiber estimates, representation comparisons and interlacing mass bounds
to derive the transvection transfer result from the core fiber laws.
-/

import P.Arithmetic.T.TransvectionFiberLawDependencies
import P.Arithmetic.Q.QuantitativeWittTransferEstimates

open scoped NNReal BigOperators
namespace ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FinalReduction2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.E ArithmeticCore.E.DegreeCompatible ArithmeticCore.E.WindowWeightTheory

theorem conclusion_of_window_estimates : TransferOfCoreFiberLaws := by
  intro _hV hDim hRank hF
  obtain ⟨-, -, -, -, hFiber, -, hComparison, -, hDivisibility⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ hD hs hEnd
  obtain ⟨hKPos, hKBound⟩ := hk
  have hTNonneg : (0 : ℝ) ≤ t := by
    have h1 := hB.t_lower_bound.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact QuantitativeTransfer.normalize_with_positions F S b C J t t a e p m s hN hB hTNonneg le_rfl ha hKPos hKBound hH hρ hD hEnd
    (hDivisibility n S.κ _ _ S.kappa_nonneg3 hI).2
    (hFiber F S s hy hs).2.2.2
    (fun T hT hp => (hComparison F S s a e p m T hn hαγ hL hy hR hI hKPos hp hs hT).1)

end ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FinalReduction2
