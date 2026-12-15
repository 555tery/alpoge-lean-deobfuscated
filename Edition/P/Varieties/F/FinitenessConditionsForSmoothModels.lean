/- Reading edition
Defines smooth integral models after a linear change of coordinates over a valuation
subring and formulates uniform finiteness statements with height and degree bounds for
such ideals over number fields.
-/

import P.Varieties.E.EffectiveFiniteIdealClassification

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module SmoothHypersurfaces2.EffectiveCase2

namespace ProjectiveVarieties2.SmoothCase2

variable {N : ℕ} {A : Type} [CommRing A]

structure ImportedIsSmooth (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ IsSaturated2 (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = tangent2 I φ x

def HasSmoothModelAt (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, ImportedIsSmooth n ((move g I).comap (map O.subtype))

def FiniteModelClassification (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * cond2 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ IsSaturated2 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * cond2 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), importedIsModel n d a b I → IsLinearlyNormal I →
      (∀ v ∉ S, HasSmoothModelAt n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def Torsion2 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → FiniteModelClassification a 0 fun N d r => (2 * r) ^ G (N + d + a)

def ComputableModelFiniteness : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → FiniteModelClassification a b fun N d r => G (N + d + a + b + r)

end ProjectiveVarieties2.SmoothCase2
