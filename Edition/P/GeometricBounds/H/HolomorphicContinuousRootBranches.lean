/- Reading edition
Proves that a continuous mth root of a nowhere vanishing holomorphic function on an open
set is holomorphic when m is positive.
-/

import Mathlib

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2.ComplexBranchEstimates.ExistsRootCover.ContinuousRootBranches

theorem differentiableOn_of_pow_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (hPowBound8 : ∀ ξ ∈ O, h ξ ^ m = G ξ) (hNonzero : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have hMeas : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply hNonzero ξ hξ
    rw [← hPowBound8 ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have hdNonneg : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero hMeas (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse hdNonneg
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have hRealization : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ hdNonneg ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← hPowBound8 ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ hdNonneg) (G ξ) := by
    have := (hd.to_localInverse hdNonneg).hasDerivAt.differentiableAt
    rwa [hPowBound8 ξ hξ] at this
  have hG2 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ hG2).congr_of_eventuallyEq hRealization).differentiableWithinAt

end ArithmeticCore.MilnorWood2.Normalization2.ComplexBranchEstimates.ExistsRootCover.ContinuousRootBranches
