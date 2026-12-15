/- Reading edition
Defines effective statements that ideals with good reduction outside a finite set of
primes lie, up to linear change, in a finite list of bounded height.
-/

import P.Varieties.P.ProjectiveModelFinitenessStatements
import P.Hypersurfaces.E.EffectiveHeightAndCountingStatements

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2

namespace ProjectiveVarieties2.EffectiveCase2

def FiniteModelClassification (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond2 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated2 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond2 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), importedIsModel n d a b I → IsLinearlyNormal I →
      (∀ v ∉ S, GoodReduction2 n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → FiniteModelClassification a 0 fun N d r => (2 * r) ^ G (N + d + a)

def ComputableModelFiniteness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → FiniteModelClassification a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties2.EffectiveCase2
