/- Reading edition
Derives homogeneous relations for dominated coordinates from analytic system values and
cone estimates, then applies these relations to compare logarithmic heights.
-/

import P.AdditionalResults.B.BoundedRelationsAndHeightDescent
import P.AdditionalResults.D.DominatedCoordinateConeRelations

namespace BoundedFourierSystems

theorem System.analytic_on_nhd {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.boundedFourier s i).choose_spec.1.analytic_on_nhd X.isOpen ξ hξ

theorem dominated_coordinate_relation : DominatedCoordinateRelation := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.exists_bound8 X.analytic_on_nhd hf
  obtain ⟨G, h₁, h₂, h₃⟩ := cone_relation_of_closed_on_none (τ := Option σ) (E := ℂ × (σ → ℂ)) (by
    simp [add_comm])
    (r := relationDegreeBound2 B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_analytic_projected_parametrization X.analytic_on_nhd hy hf) (System.mem_of_closure_of_none_ne_zero X.analytic_on_nhd
      hf) hC
    (System.vanishes_on_cone_of_eventually X.analytic_on_nhd) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ :=
        homogeneous_linear_image_relation σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem coordinate_log_height_comparison : CoordinateLogHeightComparison := height_comparison_of_coordinate_rel dominated_coordinate_relation

end BoundedFourierSystems
