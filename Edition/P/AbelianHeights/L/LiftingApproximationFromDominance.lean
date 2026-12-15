/- Reading edition
Combines generic lifting for dominant maps with an approximation input to deduce the
stated lifting approximation property for finitely generated complex domains.
-/

module
public import P.AbelianHeights.A.AnalyticIntegralityCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Filter Topology

theorem lifting_approx_of_dominance_holds : liftingApproxOfDominance := by
  intro hLift hApprox B A _ _ _ _ _ _ _ _ ι hι h hh y₀
  obtain ⟨u, hu, hlift⟩ := hLift B A ι hι h hh
  obtain ⟨y, hyMem, hy⟩ := hApprox B u hu y₀
  choose x hxh hx using fun n => hlift (y n) (hyMem n)
  refine ⟨x, hxh, fun b => ?_⟩
  have hxy : ∀ n, x n (ι b) = y n b := fun n => by
    rw [← AlgHom.comp_apply, hx n]
  simpa only [hxy] using hy b

end ArithmeticCore.AbelianHeights2
