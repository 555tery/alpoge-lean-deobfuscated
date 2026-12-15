/- Reading edition
Defines natural sections over normalized charts and the existence of a projective group
model with logarithmic forms describing infinitesimal differences at the identity.
-/

module
public import P.Consequences.T.TorusExtensionsAndGroupLawStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension
variable {T : ProjectiveGroupFunctor ρ} {t : ℕ} (X : TorusExtension T t)

def HasNaturalChartSections : Prop :=
  ∀ b, ∃ σ : ∀ (R : Type) [CommRing R] [Algebra k R], {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} →
      X.CoordinateFamily R,
    (∀ (R : Type) [CommRing R] [Algebra k R] x, T.FieldInequalityAt (X.proj (σ R x)) b x.1) ∧
    ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) x y,
      (∀ l, y.1 l = f (x.1 l)) → X.map f (σ R x) = σ S y

def HasProjectiveLogFormModel : Prop :=
  ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : ProjectiveGroupFunctor ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.CoordinateFamily R ≃+ T'.CoordinateFamily R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
    (ω : importedLogForms ρ') (h : ω.g = r' + 1), Homogeneous2 ρ' ∧
    (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.CoordinateFamily R),
      φ S (X.map f P) = T'.map f (φ R P)) ∧
    T'.FieldInequalityAt (0 : T'.CoordinateFamily k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.degreeBound30 b) ∧ T'.DescribesInfinitesimalDifference o e fun a => ω.c (a.cast h.symm)

end TorusExtension
end ArithmeticResults.LogCotangent2
