/- Reading edition
Defines coordinate indices, multiplicative torus factors and local section data used to
express projective coordinates of a torus extension.
-/

module
public import P.Consequences.T.TorusExtensionProjectiveModelConditions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace TorusExtension

abbrev Index2 (r t : ℕ) : Type := Fin (r + 1) × Fin (r + 1) × Option (Fin t × Bool)

def ambientDimension (r t : ℕ) : ℕ := Fintype.card (Index2 r t) - 1

theorem card_index_eq (r t : ℕ) : Fintype.card (Index2 r t) = ambientDimension r t + 1 :=
  (Nat.sub_add_cancel Fintype.card_pos).symm

def index (r t : ℕ) : Fin (ambientDimension r t + 1) ≃ Index2 r t :=
  (Fintype.equivFinOfCardEq (card_index_eq r t)).symm

def torusFactor {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : Option (Fin t × Bool) → R
  | none => 1
  | some (j, true) => (u j : R)
  | some (j, false) => ((u j)⁻¹ : Rˣ)

@[simp] theorem torus_factor_none {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) : torusFactor u none = 1 := rfl

theorem torus_factor_mul {t : ℕ} {R : Type} [CommRing R] (u s : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    torusFactor (u * s) ε = torusFactor u ε * torusFactor s ε := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [torusFactor, mul_comm]

theorem torus_factor_map {t : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin t → Rˣ)
    (ε : Option (Fin t × Bool)) : torusFactor (fun j => Units.map (f : R →* S) (u j)) ε = f (torusFactor u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [torusFactor]

theorem is_unit_torus_factor {t : ℕ} {R : Type} [CommRing R] (u : Fin t → Rˣ) (ε : Option (Fin t × Bool)) :
    IsUnit (torusFactor u ε) := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [torusFactor]

variable {T : ProjectiveGroupFunctor ρ} {t : ℕ}

structure ChartData (E : TorusExtension T t) where
  sec : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R],
    {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0} → E.CoordinateFamily R
  sectionBound : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] x, T.FieldInequalityAt (E.proj (sec b R x)) b x.1
  baseChange5 : ∀ (b : Fin (r + 1)) (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) x y, (∀ l, y.1 l = f (x.1 l)) → E.map f (sec b R x) = sec b S y
  N : ℕ
  H : Fin (r + 1) → Fin (r + 1) → Option (Fin t × Bool) → MvPolynomial (Fin (r + 1)) k
  none_eq_pow : ∀ b b', H b b' none = MvPolynomial.X b' ^ N
  chartRestriction : ∀ (b : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.CoordinateFamily R) x, T.FieldInequalityAt Q b x →
    ∀ ε, aeval x (H b b ε) = 1
  chartCompatibility : ∀ (b b' : Fin (r + 1)) (R : Type) [CommRing R] [Algebra k R] (Q : T.CoordinateFamily R) (x x' : Fin (r + 1) → R)
    (hx : T.FieldInequalityAt Q b x) (hx' : T.FieldInequalityAt Q b' x') (s : Fin t → Rˣ),
    sec b R ⟨x, T.pointLift hx⟩ - sec b' R ⟨x', T.pointLift hx'⟩ = E.torusElement (.ofMul s) →
    ∀ b'' ε, aeval x (H b b'' ε) = x b' ^ N * aeval x' (H b' b'' ε) * torusFactor s ε
  chartVanishing : ∀ (b b' : Fin (r + 1)) (L : Type) [Field L] [Algebra k L] (Q : T.CoordinateFamily L) x, T.FieldInequalityAt Q b x → x b' = 0 →
    ∀ ε, aeval x (H b b' ε) = 0

variable {E : TorusExtension T t}

def ChartData.liftedCoords3 (D : E.ChartData) (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R]
    (x : Fin (r + 1) → R) (u : Fin t → Rˣ) : Fin (ambientDimension r t + 1) → R :=
  fun c => x (index r t c).2.1 * aeval x (D.H b (index r t c).1 (index r t c).2.2) * torusFactor u (index r t c).2.2

end TorusExtension
end ArithmeticResults.LogCotangent2
