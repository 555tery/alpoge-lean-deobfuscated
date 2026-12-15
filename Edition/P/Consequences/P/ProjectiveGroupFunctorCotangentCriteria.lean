/- Reading edition
Defines criteria for deriving closed generating differential forms and polynomial
subtraction laws from a projective group functor using dual numbers.
-/

module
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure ProjectiveGroupFunctor (ρ : ι → MvPolynomial (Fin (r + 1)) k) : Type 1 where
  CoordinateFamily : ∀ (R : Type) [CommRing R] [Algebra k R], Type
  [group : ∀ (R : Type) [CommRing R] [Algebra k R], AddCommGroup (CoordinateFamily R)]
  map : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S], (R →ₐ[k] S) → CoordinateFamily R →+ CoordinateFamily S
  map_id : ∀ {R : Type} [CommRing R] [Algebra k R] (P : CoordinateFamily R), map (AlgHom.id k R) P = P
  map_map : ∀ {R S T : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] T) (P : CoordinateFamily R), map f' (map f P) = map (f'.comp f) P
  degreeBound30 : Fin (r + 1) → Prop
  FieldInequalityAt : ∀ {R : Type} [CommRing R] [Algebra k R], CoordinateFamily R → Fin (r + 1) → (Fin (r + 1) → R) → Prop
  pointLift : ∀ {R : Type} [CommRing R] [Algebra k R] {P : CoordinateFamily R} {j x}, FieldInequalityAt P j x → x j = 1 ∧ ∀ i, aeval x (ρ i) = 0
  chartOf2 : ∀ {R : Type} [CommRing R] [Algebra k R] [Nontrivial R] {P : CoordinateFamily R} {j x}, FieldInequalityAt P j x → degreeBound30 j
  exists_point_of_chart_solution : ∀ {R : Type} [CommRing R] [Algebra k R] {j} {x : Fin (r + 1) → R}, degreeBound30 j → x j = 1 →
    (∀ i, aeval x (ρ i) = 0) → ∃ P : CoordinateFamily R, FieldInequalityAt P j x
  ext : ∀ {R : Type} [CommRing R] [Algebra k R] {P Q : CoordinateFamily R} {j x}, FieldInequalityAt P j x → FieldInequalityAt Q j x → P = Q
  compatible3 : ∀ {R : Type} [CommRing R] [Algebra k R] {P : CoordinateFamily R} {i j x y}, FieldInequalityAt P j x → FieldInequalityAt P i y → x = x i • y
  smul : ∀ {R : Type} [CommRing R] [Algebra k R] {P : CoordinateFamily R} {i j x} {u : R}, degreeBound30 i → FieldInequalityAt P j x → u * x i = 1 →
    FieldInequalityAt P i (u • x)
  mapsTo3 : ∀ {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) {P : CoordinateFamily R} {j x},
    FieldInequalityAt P j x → FieldInequalityAt (map f P) j fun l => f (x l)
  cover : ∀ {L : Type} [Field L] [Algebra k L] (P : CoordinateFamily L), ∃ j x, FieldInequalityAt P j x
  isOpen : ∀ {R : Type} [CommRing R] [Algebra k R] (P : CoordinateFamily R) (j), ∃ I : Ideal R,
    ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S), (∃ y, FieldInequalityAt (map f P) j y) ↔ I.map f = ⊤

attribute [instance] ProjectiveGroupFunctor.group

namespace ProjectiveGroupFunctor
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)

def DescribesInfinitesimalDifference (o : Fin (r + 1)) (e : Fin (r + 1) → k)
    (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (b : Fin (r + 1)) (x y : Fin (r + 1) → R) (P Q : T.CoordinateFamily (DualNumber R)),
    T.FieldInequalityAt P b (fun l => inl (x l) + inr (y l)) → T.FieldInequalityAt Q b (fun l => inl (x l)) →
    T.FieldInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a b l) * y l)

def AdditiveAtIdentity (o : Fin (r + 1)) (e : Fin (r + 1) → k) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Fin (r + 1) → R) (P Q : T.CoordinateFamily (DualNumber R)),
    T.FieldInequalityAt P o (fun a => inl (algebraMap k R (e a)) + inr (m a)) →
    T.FieldInequalityAt Q o (fun a => inl (algebraMap k R (e a)) + inr (m' a)) →
    T.FieldInequalityAt (P + Q) o fun a => inl (algebraMap k R (e a)) + inr (m a + m' a)

def Has2 {L : Type} [Field L] [Algebra k L] (P : T.CoordinateFamily L) (x : Fin (r + 1) → L) : Prop :=
  ∃ j, x j ≠ 0 ∧ T.FieldInequalityAt P j ((x j)⁻¹ • x)
end ProjectiveGroupFunctor

def InfinitesimalFormExistence : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : ProjectiveGroupFunctor ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k), T.FieldInequalityAt (0 : T.CoordinateFamily k) o e → T.AdditiveAtIdentity o e ∧
    ∃ (M : ℕ) (c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k),
      (∀ a b l, (c a b l).IsHomogeneous M) ∧ (∀ a b, ∑ l, c a b l * X l = 0) ∧ T.DescribesInfinitesimalDifference o e c

def InfinitesimalFormClosedness : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : ProjectiveGroupFunctor ρ)
    (o : Fin (r + 1)) (e : Fin (r + 1) → k) (c), T.FieldInequalityAt (0 : T.CoordinateFamily k) o e → T.AdditiveAtIdentity o e → T.DescribesInfinitesimalDifference o e c →
    ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), T.degreeBound30 b → x b = 1 →
      (∀ i, aeval x (ρ i) = 0) → ∀ a (D D' : Derivation k L L),
      D (∑ l, aeval x (c a b l) * D' (x l)) - D' (∑ l, aeval x (c a b l) * D (x l)) =
        ∑ l, aeval x (c a b l) * (⁅D, D'⁆ : Derivation k L L) (x l)

def PolynomialSubtractionLawExistence : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (T : ProjectiveGroupFunctor ρ),
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ∀ (L : Type) [Field L] [Algebra k L] (P Q : T.CoordinateFamily L) x y, T.Has2 P x → T.Has2 Q y →
        (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
        ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → T.Has2 (P - Q) fun l => aeval (Sum.elim x y) (law j l)

def OrdinaryCotangentRealization : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : ProjectiveGroupFunctor ρ, (∀ j, T.degreeBound30 j) → ∃ (ω : importedLogForms ρ) (G : ω.importedGroupLaw), ω.Spanning2 ∧ ω.Closed2 ∧
      (∀ b, ω.Λ b = ∅) ∧ ∀ (L : Type) [Field L] [Algebra k L],
        ∃ e : T.CoordinateFamily L ≃+ G.RationalPoint2 L, ∀ P x, (e P).Has2 x ↔ T.Has2 P x

def CotangentRealizationReduction : Prop := InfinitesimalFormExistence → InfinitesimalFormClosedness → PolynomialSubtractionLawExistence → OrdinaryCotangentRealization

end ArithmeticResults.LogCotangent2
