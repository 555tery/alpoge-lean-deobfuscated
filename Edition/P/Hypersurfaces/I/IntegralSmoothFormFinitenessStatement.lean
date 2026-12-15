/- Reading edition
States that for every degree at least three and every finitely generated integrally closed
characteristic-zero domain, smooth homogeneous forms fall into finitely many equivalence
classes under the general linear group over the domain.
-/

import P.Hypersurfaces.S.SmoothFormsAndHyperbolicity

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces2.Quantitative2

def FinitelyManyUpToEquivalence : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    IsSmoothForm2 F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end SmoothHypersurfaces2.Quantitative2
