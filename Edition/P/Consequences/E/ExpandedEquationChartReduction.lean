/- Reading edition
Combines two auxiliary hypotheses to obtain a result for expanded equations and pairs of
chart representatives by passing to an algebraic closure.
-/

module
public import P.Consequences.G.GenericDifferentialsAndChartTangents

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.Specialization16

theorem chart_reduction_via_algebraic_closure : GenericRelationsOnTangentsReduction := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ hExpansion L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let localizationLift2 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := localizationLift2.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (localizationLift2.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : IsTangentData ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := GenericRelationsOnTangentsReduction.tangent_vanishing_of_generic_deriv S hC hgen hExpansion (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end ArithmeticResults.LogCotangent2
