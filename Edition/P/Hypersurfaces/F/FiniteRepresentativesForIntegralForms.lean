/- Reading edition
Defines two finiteness statements for S-integral forms under invertible integral
substitutions, including a computable cardinality bound in the smooth case.
-/

import P.Hypersurfaces.E.EffectiveHeightAndOrbitStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces2.Vojta

def CountIntegralOrbits : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)),
    (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ G (n + d) * cond2 S) ∧ ∀ F, F.IsHomogeneous d → IsSmoothForm2 F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K), F = subst g.val F₀

def FiniteOrbitsOfJacobianCondition : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))),
  S.Finite → ∀ D : S.integer K, D ≠ 0 → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d →
      (∀ i, ∃ N : ℕ, D • (X i : MvPolynomial (Fin n) (S.integer K)) ^ N ∈
        Ideal.span (insert F (Set.range fun j => pderiv j F))) →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

end SmoothHypersurfaces2.Vojta
