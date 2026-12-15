/- Reading edition
Constructs the required auxiliary data for every number of variables and degree using the
universal homogeneous polynomial with independent coefficient variables over ℤ.
-/

import P.Hypersurfaces.H.HypersurfaceReductionFrames
import P.Hypersurfaces.H.HomogeneousIdealElimination

namespace SmoothHypersurfaces2
open MvPolynomial IdealClosure

theorem universal_form_data_nonempty : EliminationExists := by
  intro n d
  obtain ⟨U, hU⟩ : ∃ U : MvPolynomial (Fin n) (MvPolynomial (degreeMonomials n d) ℤ), U = ∑ α : degreeMonomials n d, monomial α.1 (X α) := ⟨_, rfl⟩
  have hom : U.IsHomogeneous d := by rw [hU]; exact IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (mem_finsupp_antidiag_iff_degree.1 α.2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPolynomial (degreeMonomials n d) ℤ →+* MvPolynomial (MultiIndex n) ℤ, ∀ α, ρ (X α) = X α.1 := ⟨(rename Subtype.val).toRingHom, fun α => rename_X _ α⟩
  have e : ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin n) A), F.IsHomogeneous d → ∀ j, map ((val F).comp ρ) (pderiv j U) = pderiv j F := fun A _ F hF j => by
    rw [← pderiv_map, hU, map_sum]
    refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun α _ => ?_) ((sum_monomial_antidiag_of_homogeneous (e := d) hF).trans (if_pos rfl)))
    rw [map_monomial, RingHom.comp_apply, hρ, val, eval₂Hom_X']
  obtain ⟨s, N, φ, G, h1, h2⟩ := elim (U := fun j => pderiv j U) fun j => hom.pderiv
  refine ⟨⟨s, N, fun l => ρ (φ l), fun l i j => map ρ (G l i j), fun A _ F hF l i => ?_, fun L _ F h0 hF hFProp => h2 L ((val F).comp ρ) fun i => ?_⟩⟩
  · have := congrArg (map ((val F).comp ρ)) (h1 l i)
    simp only [map_sum, map_mul, map_pow, map_C, map_X, e A F hF] at this
    simp only [map_map]
    exact this.symm
  · simp only [e L F hF]
    exact X_mem_radical_span_pderiv h0 hF i fun k _ ψ a b => congrFun (hFProp k (ψ.comp C) (ψ ∘ X) ((ev ψ F).trans a) fun j => (ev ψ _).trans (b j)) i

end SmoothHypersurfaces2
