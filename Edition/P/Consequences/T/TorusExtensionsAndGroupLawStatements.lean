/- Reading edition
Defines torus extensions of projective group functors and formulates existence statements
for compatible projective models, infinitesimal forms and imported group laws.
-/

module
public import P.Consequences.P.ProjectiveGroupFunctorCotangentCriteria

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

structure TorusExtension (T : ProjectiveGroupFunctor ρ) (t : ℕ) : Type 1 where
  CoordinateFamily : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (CoordinateFamily R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → CoordinateFamily R →+ CoordinateFamily S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : CoordinateFamily R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (P : CoordinateFamily R), map f' (map f P) = map (f'.comp f) P
  proj : ∀ {R : Type} [CommRing R] [Algebra k R], CoordinateFamily R →+ T.CoordinateFamily R
  proj_map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : CoordinateFamily R),
    proj (map f P) = T.map f (proj P)
  torusElement : ∀ {R : Type} [CommRing R] [Algebra k R], Additive (Fin t → Rˣ) →+ CoordinateFamily R
  torusElementMap : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (u : Fin t → Rˣ),
    map f (torusElement (.ofMul u)) = torusElement (.ofMul fun j => Units.map (f : R →* S) (u j))
  torusElementInjective : ∀ {R : Type} [CommRing R] [Algebra k R], Function.Injective (torusElement (R := R))
  exact : ∀ {R : Type} [CommRing R] [Algebra k R] (P : CoordinateFamily R), proj P = 0 ↔ ∃ u, torusElement u = P
  lift : ∀ {R : Type} [CommRing R] [Algebra k R] (P : T.CoordinateFamily R), ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ f ∈ s,
    ∃ Q : CoordinateFamily (Localization.Away f), proj Q = T.map (IsScalarTower.toAlgHom k R (Localization.Away f)) P

attribute [instance] TorusExtension.group

def ImportedGroupLawExistence : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (T : ProjectiveGroupFunctor ρ) (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.FieldInequalityAt (0 : T.CoordinateFamily k) o e →
    ∀ (ω : importedLogForms ρ) (h : ω.g = r + 1), (∀ b, ω.Λ b = ∅ ↔ T.degreeBound30 b) →
      T.DescribesInfinitesimalDifference o e (fun a => ω.c (a.cast h.symm)) →
      ∃ G : ω.importedGroupLaw, ω.Spanning2 ∧ ω.Closed2 ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.CoordinateFamily L ≃+ G.RationalPoint2 L, ∀ P x, (e P).Has2 x ↔ T.Has2 P x

def DeriveImportedGroupLaw : Prop := InfinitesimalFormExistence → InfinitesimalFormClosedness → PolynomialSubtractionLawExistence → ImportedGroupLawExistence

def TorusExtensionModelExistence : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : ProjectiveGroupFunctor ρ, (∀ j, T.degreeBound30 j) → ∀ (t : ℕ) (X : TorusExtension T t),
    ∃ (r' n : ℕ) (ρ' : Fin n → MvPolynomial (Fin (r' + 1)) k) (T' : ProjectiveGroupFunctor ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.CoordinateFamily R ≃+ T'.CoordinateFamily R) (o : Fin (r' + 1)) (e : Fin (r' + 1) → k)
      (ω : importedLogForms ρ') (h : ω.g = r' + 1), Homogeneous2 ρ' ∧
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.CoordinateFamily R),
        φ S (X.map f P) = T'.map f (φ R P)) ∧
      T'.FieldInequalityAt (0 : T'.CoordinateFamily k) o e ∧ (∀ b, ω.Λ b = ∅ ↔ T'.degreeBound30 b) ∧ T'.DescribesInfinitesimalDifference o e fun a => ω.c (a.cast h.symm)

def DeriveTorusExtensionModel : Prop := InfinitesimalFormExistence → TorusExtensionModelExistence

end ArithmeticResults.LogCotangent2
