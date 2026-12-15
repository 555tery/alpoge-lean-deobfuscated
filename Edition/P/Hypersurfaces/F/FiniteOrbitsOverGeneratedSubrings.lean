/- Reading edition
Uses specialization and substitution identities to obtain finitely many representatives
over an algebraically closed field for smooth forms of degree at least three over finitely
generated subrings.
-/

import P.Hypersurfaces.S.SpecializationAndGeometricOrbits
import P.Hypersurfaces.F.FiniteNoetherianSpecializationCovers
import P.Hypersurfaces.F.FiniteFieldModelsForValuationSubrings

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2

theorem finite_orbits_over_generated_subring : SubstitutionLaws → GenericOrbitFiniteness → GeometricOrbitFiniteness := fun hPrem st n d d3 Ω _ _ _ T => by
  classical
  obtain ⟨F, _, _, _, T', j, fg, hjSpec, hj⟩ := ValuationFieldModels.field T
  obtain ⟨S, s1, s2, hSProp⟩ := NoetherianSpecializationCovers.exists_finite_specialization_cover (Φ := fun P u => ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : degreeMonomials n d → F,
    (∀ O : ValuationSubring F, (∀ c ∈ T', c ∈ O) → GoodReduction3 O (formOfCoefficients y)) → (∀ Q ∈ P, aeval y Q = 0) → aeval y u ≠ 0 →
      ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (formOfCoefficients y)) ∈ s) fun K _ _ x t => (st n d K x d3 t).imp fun u h => ⟨h.1, h.2 F Ω T' fg⟩
  choose! s hs using s2
  refine ⟨s1.toFinset.biUnion s, fun G hG hGAux => ?_⟩
  obtain ⟨y, e⟩ : ∃ y : degreeMonomials n d → F, formOfCoefficients y = map j G := ⟨_, NoetherianSpecializationCovers.sum_monomial_antidiag_eq_of_homogeneous (hG.map j)⟩
  obtain ⟨q, hqMem, a, a'⟩ := hSProp F y
  obtain ⟨γ, h⟩ := hs q hqMem y (fun O hO => (hj O hO).elim fun i hiMem =>
    ⟨map i G, by rw [map_map, hiMem, e], ((hPrem n _ G).2.2.2.2.2.1 _ i).2.2.2.2 hGAux⟩) a a'
  rw [e, map_map, hjSpec] at h
  exact ⟨γ, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 hqMem, h⟩⟩

end SmoothHypersurfaces2
