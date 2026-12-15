/- Reading edition
Combines five auxiliary estimates, including weighted degree and coefficient support
bounds, to derive the high-degree coefficient result under weighted span laws and two
further hypotheses.
-/

import P.Arithmetic.T.TranslatedWittColumnVanishingCriteria

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses

theorem cone_bound_of_auxiliary_estimates : UniversalColumnCoeffReduction → DirectionalSlotDegreeBound → TranslatedWittVanishing → TranslatedWittSubmoduleReduction →
    ColumnEvaluationFiltrationBound → HighDegreeCoeffAssembly := by
  intro hG hComponentAux hPeriodInput3 hStepMap hSE hSL hL4 hMapMem2 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ hBMax hB hQ hDir hSpan hGood24 hidx hSlotDegreeEq
  obtain ⟨G, h1, h2, h3, h4⟩ := hG hL4 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ hGood24 hidx
  rw [h1 ν]
  refine hSE hSL p m c d K S ι κ η ν w 𝔅 k G hSpan ?_ h4
  refine hStepMap hPeriodInput3 hMapMem2 p m B d K _ ι (coefficientSubmodule2 𝔅) G hBMax hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine hComponentAux p m B T K _ ι κ Q (CoordinateFamily.map C x) (universalWittMatrix p m S ι κ) a k I ha hDir hSlotDegreeEq e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (coefficientSubmodule2 𝔅).zero_mem)

end ArithmeticCore.FixedDegree2
