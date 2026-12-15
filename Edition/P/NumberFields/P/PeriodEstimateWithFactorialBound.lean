/- Reading edition
Combines two assumed estimates to retain the chosen set and replace its numerical bound B
with 9B multiplied by B factorial.
-/

import P.NumberFields.P.PeriodHeightReductionCriteria

namespace ArithmeticCore.NumberFields.Constants2

theorem period_estimate_with_factorial_bound : BoundOfDiscriminantAndHeightEstimates := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [parameterBound4, logRootDiscriminant] at h2
  beta_reduce at h1 ⊢
  linarith

end ArithmeticCore.NumberFields.Constants2
