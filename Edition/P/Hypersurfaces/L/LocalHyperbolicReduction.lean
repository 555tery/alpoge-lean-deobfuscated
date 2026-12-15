/- Reading edition
Derives the required local implication from the hypotheses on a family of maps by applying
the given neighborhood condition at each point of the domain.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hypersurfaces.C.ComplexLineHessianEstimates

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace SmoothHypersurfaces2

theorem local_consequence_of_neighborhoods : ArithmeticCore.Hyperbolic2.leviFormCalculus → LogWeightLocalEstimates := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o analyticAt_chart algebraic_coord hPairRel h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (analyticAt_chart a y m).continuousAt
  have height_bound_of_offdiag : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((algebraic_coord y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (height_bound_of_offdiag y m).continuousWithinAt,
    fun y m => ⟨_, (height_bound_of_offdiag y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, finiteness_branch_of_auxiliary_results⟩ := ComplexLineHessianBounds.hDep2 (hPairRel.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have slotLabels : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, hrZeroCond, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (finiteness_branch_of_auxiliary_results.and slotLabels))
  refine ⟨r, hrZeroCond, c', c1, fun z hz ψ hψ hMax2 M hM => ?_⟩
  obtain ⟨s1, s2, hSumEstimate3⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    ComplexLineHessianBounds.shiftDerivation (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (analyticAt_chart a z hSumEstimate3) ((h z hSumEstimate3).2.2 a) (M j)
  exact ComplexLineHessianBounds.sup2 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (algebraic_coord z hSumEstimate3) (h z hSumEstimate3).1 a1 a2 a3 hMax2

end SmoothHypersurfaces2
