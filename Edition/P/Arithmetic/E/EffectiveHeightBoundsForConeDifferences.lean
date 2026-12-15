/- Reading edition
Defines polynomial zero sets with a distinguished parameter and states a partial recursive
height bound in terms of the field discriminant for differences of suitable cones.
-/

import P.Hyperbolicity.P.ProjectiveDiscChainSeparation
import P.Vojta.E.EncodedPolynomialAndAtlasCertificates

namespace ArithmeticCore.SearchHeights2

open NumberField Module Height V.SchemeSetting2

def commonZerosAtParameter {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List SearchProcedure2) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def PartialHeightSearchUnderHyperbolicity : Prop := ∃ f : (ℕ × SearchProcedure2 × List SearchProcedure2 × List SearchProcedure2) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : SearchProcedure2) (G H : List SearchProcedure2) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N G, c • y ∈ commonZerosAtParameter θ N G) →
    (∀ c : ℂ, ∀ y ∈ commonZerosAtParameter θ N H, c • y ∈ commonZerosAtParameter θ N H) →
    Hyperbolic2.importedHyperbolicModulo (commonZerosAtParameter θ N G \ {0}) (commonZerosAtParameter θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ commonZerosAtParameter t N G \ commonZerosAtParameter t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end ArithmeticCore.SearchHeights2
