/- Reading edition
Proves that for each dimension g some number field carries an abelian variety of dimension
g with a Siegel period matrix under an embedding and good reduction outside a finite set.
-/

import P.AdditionalResults.P.PrimaryIntermediateHub
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.Periods.A.AlgebraicPeriodLatticeRealization

namespace PeriodLatticeRealization

open ArithmeticCore.AbelianHeights2 NumberField IsDedekindDomain

theorem exists_abelian_variety_with_period (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety2 K) (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
    A.dim = g ∧ sourceSiegel Ω ∧ A.hasPeriodMatrix σ Ω ∧ ∀ w ∉ S, A.HasGoodReductionAt2 w := by
  obtain ⟨K, _, X, σ, U, t, u, Ω, N, d, x, s, n, k⟩ := exists_period_lattice_realization g
  obtain ⟨-, S, good⟩ := goodReduction_almost_everywhere K X
  refine ⟨K, inferInstance, ⟨X.X, X.grp, X.proper, X.integral⟩, σ, Ω, S, d, s, ⟨U, t, u, N, ⟨x.1, x.2, x.3, x.4⟩, n, k⟩,
    fun w hw γ hγ ⟨p, prime, e, above, inertia⟩ m P hm hP => ?_⟩
  exact good w hw ⟨γ.toRingEquiv, fun z hz => hγ ⟨z, hz⟩⟩ ⟨⟨p, e, above⟩, fun z hz => by simpa using inertia z hz⟩ m P
    (by simpa [AbelianVarietyGalois.placeDividesInt] using hm) hP

end PeriodLatticeRealization
