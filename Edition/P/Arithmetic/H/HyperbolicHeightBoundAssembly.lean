/- Reading edition
Combines the complex witness dichotomy with search criteria for entire curves to derive
the hyperbolic logarithmic height bound from bounded specialization domains.
-/

import P.Arithmetic.N.NormalizedLiftHeightDichotomy

noncomputable section

namespace ArithmeticCore.ProjectiveHeights2

open MvPolynomial V.Vojta Hyperbolic2 Brody2 LogarithmicHyperbolicReduction

theorem logarithmic_hyperbolic_reduction : LogarithmicHyperbolicReduction := by
  intro hEstimates hPG hGrowthData G hPBound2 g M E hMg hE F _ _ σ θ hθ y hy hCases
  rcases height_bound_or_complex_witness hEstimates hPBound2 hMg hE σ hθ hy with hle | ⟨k, _, η, b, hk, hCoeffEq32, hEtaLogSq, hClosed4, hgen⟩
  · exact hle
  exfalso
  obtain ⟨-, hEtaLogSq⟩ := hEtaLogSq
  let thetaImage : k := ⟨σ θ, hk⟩
  have hRangeAux : ∀ x : Fin (M + 1) → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin (M + 1)) k),
      f.IsHomogeneous a → aeval η f = 0 → aeval x f = 0) → x ∈ zerosAt2 (σ θ) E := by
    intro x hx0 hx
    refine ⟨hx0, fun P hP => ?_⟩
    obtain ⟨a, ha⟩ := hE P hP
    have h1 := hx a (specializeNone thetaImage P) (homogeneous_specialize_parameter thetaImage ha.1) (by rw [aeval_specialize_parameter]; exact hEtaLogSq P hP)
    rw [aeval_specialize_parameter] at h1
    exact h1
  refine hgen ?_
  rcases hCases with hNoCurve | ⟨s, a, h, hEvalEq6, hVal2, hCardAux⟩
  · exact hGrowthData k (M + 1) _ η b hNoCurve hCoeffEq32 hRangeAux
  · refine hPG k (M + 1) _ {x | value2 (σ θ) x h = 0} η b a (specializeNone thetaImage h) hCardAux hCoeffEq32 hRangeAux
      (homogeneous_specialize_parameter thetaImage hEvalEq6.1) (fun x hx => by rw [aeval_specialize_parameter]; exact hx) fun h0 => hVal2 ?_
    have h1 := hClosed4 a (specializeNone thetaImage h) (homogeneous_specialize_parameter thetaImage hEvalEq6.1) h0
    rw [aeval_specialize_parameter] at h1
    refine (map_eq_zero σ).mp ((map_aeval_int17 σ _ h).trans (Eq.trans ?_ h1))
    refine congrArg (fun f => aeval f h) (funext fun o => ?_)
    cases o <;> rfl

end ArithmeticCore.ProjectiveHeights2
