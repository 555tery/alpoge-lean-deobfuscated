/- Reading edition
Defines interleaved coordinates y_i and θ·y_i from a primitive integral element θ, a
determinant pairing with a derivation basis, vanishing conditions on a divisor support,
and a structure packaging homogeneous generators into a pair.
-/

module
public import P.Vojta.S.SchemeChartsAndBadPlaces

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module MvPolynomial

def interleaveWithTheta {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def IsDetPairing {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (shiftDerivation : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => shiftDerivation j (v i)).det

namespace SmoothProjModel

variable {k : Type} [Field k] [NumberField k] (V : SmoothProjModel k)

instance instCharZeroFunctionField : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def thetaInterleavedCoords (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  interleaveWithTheta V.M θ fun i => V.coord i / V.coord 0

theorem thetaCoords_zero (θ : 𝓞 k) : V.thetaInterleavedCoords θ 0 = 1 := by
  simp [thetaInterleavedCoords, interleaveWithTheta, div_self (V.coordNeZero 0)]

theorem thetaCoords_ne_zero (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.thetaInterleavedCoords θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.coordNeZero _) (V.coordNeZero 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def VanishesOnSupport (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.chart2 ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.thetaInterleavedCoords θ i / V.thetaInterleavedCoords θ j) g

def IsLocalUnitAlong (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ IsRegularAt2 x u ∧ ∀ f : V.K, IsRegularAt2 x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    IsRegularAt2 x (f * u⁻¹)

structure ArithmeticData (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  hThetaNe3 : θ ≠ 0
  hThetaGenerates : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  hCoordsGenerate : IntermediateField.adjoin ℚ (Set.range (V.thetaInterleavedCoords θ)) = ⊤
  shiftDerivation : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  gensVanish : ∀ j, V.VanishesOnSupport θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.VanishesOnSupport θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.thetaInterleavedCoords θ) (g j) ≠ 0

variable {V}

noncomputable def ArithmeticData.toPair2 {D : V.X.IdealSheafData} (d : V.ArithmeticData D) : StatementData.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.thetaInterleavedCoords d.θ
  x_zero := V.thetaCoords_zero d.θ
  x_ne := V.thetaCoords_ne_zero d.θ d.hThetaNe3
  auxProof := d.hCoordsGenerate
  n := V.dim
  shiftDerivation := d.shiftDerivation
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end SmoothProjModel

end ArithmeticCore.V.SchemeSetting2
