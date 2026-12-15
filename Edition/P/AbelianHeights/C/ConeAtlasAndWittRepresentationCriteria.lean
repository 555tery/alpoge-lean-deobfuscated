/- Reading edition
Defines cone presentations by graded atlases and formulates criteria connecting bounded
polynomial representatives, Witt coordinate realizations, and regular functions with
affine centers.
-/

module
public import P.AbelianHeights.A.AtlasModelsAndWittBoundStatements
public import P.AbelianHeights.T.ThetaConeRegularityStatement

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial SlotRelation

structure Cone.AtlasPresentation (𝒞 : Cone) {k : Type} [Field k] {𝒮 : ProductCompatibility k} (𝒜 : LiftingAtlas 𝒮) where
  toBase : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* 𝒮.Base
  projection2 : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] 𝒮.Red
  quotientSurjective : Function.Surjective toBase
  projectionSurjective : Function.Surjective projection2
  kerProjection : RingHom.ker toBase = 𝒞.I
  mapBot2 : RingHom.ker projection2 = 𝒞.I.map (map (Int.castRingHom k))
  redToBase : ∀ G, 𝒮.red (toBase G) = projection2 (map (Int.castRingHom k) G)
  exists_homogeneous_chart_numerator : ∀ d, ∀ c ∈ 𝒮.grade d, ∃ G, G.IsWeightedHomogeneous 𝒞.lossWeight d ∧ projection2 G = c
  index : 𝒮.Frame ↪ 𝒞.Φ
  final_consequence : 𝒮.Frame → 𝒮.Coord → 𝒞.θ
  frame_eq : ∀ f i, 𝒮.frame f i = toBase (X (.inl (final_consequence f i)))
  jacobianEq : ∀ f, 𝒮.jacobian f = toBase (𝒞.W (index f))
  mapSpec : ∀ φ, φ ∉ Set.range index → projection2 (map (Int.castRingHom k) (𝒞.W φ)) = 0
  covers : ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (α : 𝒞.A),
    IsUnit (x (𝒮.red (toBase (𝒞.Δ α)))) → 𝒜.AdmissibleCondition x
  regular : ∀ (x : 𝒮.Red →ₐ[k] k) (α : 𝒞.A), x (𝒮.red (toBase (𝒞.Δ α))) ≠ 0 →
    𝒜.Regular2 (x : 𝒮.Red →+* k) ∧ ∃ f, x (𝒮.red (𝒮.jacobian f)) ≠ 0

def Cone.HasEventualLinearLossAtlas (𝒞 : Cone) (g e b : ℕ) : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    ∃ (𝒮 : ProductCompatibility (PrimeCoordinates.PrimeFieldClosure p)) (𝒜 : LiftingAtlas 𝒮), Nonempty (𝒞.AtlasPresentation 𝒜) ∧ 𝒮.dim = g ∧
      𝒮.lossWeight p = (p * e + b : ℕ)

namespace SlotRelation

def AtlasImpliesRegularFunctionsAndCenters : Prop := ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → 𝒞.HasEventualLinearLossAtlas g e b → 𝒞.WittLiftProperty g e b

def BoundedHomogeneousRepresentatives2 : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (k : Type) [CommRing k] (d : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k),
    G.IsWeightedHomogeneous 𝒞.lossWeight d → ∃ G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k,
      G'.IsWeightedHomogeneous 𝒞.lossWeight d ∧ G'.totalDegree ≤ d + c ∧
        G - G' ∈ 𝒞.I.map (map (Int.castRingHom k))

def WittPointDerivationRealization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (𝒞 : Cone) (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (ρ : 𝒞.AtlasPresentation 𝒜) (A : Type) [CommRing A] [Algebra k A]
    (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A), (∀ G ∈ 𝒞.I, aeval y G = 0) →
      ∃ (x : 𝒮.Red →ₐ[k] A) (δ : 𝒮.Base → A), IsPDerivation p ((x : 𝒮.Red →+* A).comp 𝒮.red) 1 δ ∧
        (∀ l, x (ρ.projection2 (X l)) = (y l).coeff 0) ∧
        (∀ G, x (𝒮.red (ρ.toBase G)) = (aeval y G).coeff 0) ∧
        ∀ G, δ (ρ.toBase G) = (aeval y G).coeff 1

def WittLawsImplyDerivationRealization : Prop := WittSecondCoeffPDerivation → WittPointDerivationRealization

def BoundedWittPolynomialRealization : Prop :=
  ∀ 𝒞 : Cone, ∃ c : ℕ, ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (𝒮 : ProductCompatibility k)
    (𝒜 : LiftingAtlas 𝒮) (ρ : 𝒞.AtlasPresentation 𝒜) (f : 𝒮.Frame) (w : ℕ) (P : MvPolynomial 𝒮.Coord 𝒮.Red),
    (∀ I : 𝒮.Coord →₀ ℕ, P.coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ P.coeff I ∈ 𝒮.grade d) →
      ∃ Q : CoordPolynomial k 𝒞.depth, Q.IsWeightedHomogeneous (fun v => 𝒞.lossWeight v.1.1 * p ^ v.1.2) w ∧
        Q.totalDegree ≤ w + c ∧ weightedTotalDegree (fun v => v.1.2) Q ≤ P.totalDegree ∧
        ∀ (A : Type) [CommRing A] [Algebra k A] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) A) (x : 𝒮.Red →ₐ[k] A),
          (∀ l, x (ρ.projection2 (X l)) = (y l).coeff 0) → ev k _ y Q =
            eval₂ (x : 𝒮.Red →+* A) (fun i => (y (.inl (ρ.final_consequence f i))).coeff 1) P

def BoundedRepsImplyWittRealization : Prop := BoundedHomogeneousRepresentatives2 → BoundedWittPolynomialRealization

def AtlasRegularityAssembly : Prop :=
  WittSecondCoeffPDerivation → WittPointDerivationRealization → BoundedWittPolynomialRealization → FiniteFamilyNonvanishing → AtlasImpliesRegularFunctionsAndCenters

end SlotRelation

end ArithmeticCore.AbelianHeights2
