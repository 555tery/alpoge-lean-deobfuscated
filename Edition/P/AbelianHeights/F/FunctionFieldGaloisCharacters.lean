/- Reading edition
Sets up the algebraic closure of a rational function field with integral closures over t
and 1/t. States reductions bounding p-torsion Galois characters unramified at places and
constructing Frobenius-twisted places.
-/

import Mathlib

noncomputable section
namespace ArithmeticCore.AbelianHeights2.ArtinSchreier
open Function

abbrev algClosureRatFunc (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def rationalVariable (k : Type) [Field k] : algClosureRatFunc k := algebraMap (RatFunc k) (algClosureRatFunc k) RatFunc.X

variable {k : Type} [Field k]

abbrev integralClosureOver (u : algClosureRatFunc k) : Subalgebra (Algebra.adjoin k {u}) (algClosureRatFunc k) :=
  integralClosure (Algebra.adjoin k {u}) (algClosureRatFunc k)

def fixingGroupOverT (s : Set (algClosureRatFunc k)) : Subgroup (algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k) :=
  fixingSubgroup _ (insert (rationalVariable k) s ∪ {x | IsAlgebraic k x})

def AgreeModMaximal {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def IsUnramifiedCharacter {s : Set (algClosureRatFunc k)} {M : Type} [Group M] (χ : fixingGroupOverT s →* M) : Prop :=
  (∃ s' : Set (algClosureRatFunc k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (algClosureRatFunc k)), (∀ c, algebraMap k _ c ∈ O) → AgreeModMaximal O σ.1 id → χ σ = 1

def DualNumberFieldCriterion : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def ValuationRingExtension : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def InjectiveOfAlgebraicOverRange : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def GaloisActsTransitivelyOnLifts : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def ValuationAtMaximalIdeal : Prop := ∀ (k : Type) [Field k] (u : algClosureRatFunc k) (P : Ideal (integralClosureOver u)),
  u = rationalVariable k ∨ u = (rationalVariable k)⁻¹ → P.IsMaximal → (∀ x : integralClosureOver u,
      ∃ c : integralClosureOver u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (algClosureRatFunc k), (∀ x, x ∈ O ↔ ∃ a b : integralClosureOver u, b ∉ P ∧ x * b = a) ∧
      ∀ x : integralClosureOver u, x.1 ∈ O.nonunits ↔ x ∈ P

def IntegralAtZeroAndInftyConstant : Prop := ∀ (k : Type) [Field k] (y : algClosureRatFunc k),
    y ∈ integralClosureOver (rationalVariable k) → y ∈ integralClosureOver (rationalVariable k)⁻¹ →
  IsAlgebraic k y

def ArtinSchreierIntegralSolution : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (algClosureRatFunc k))
  (χ : fixingGroupOverT s →* Multiplicative (ZMod p)) (u : algClosureRatFunc k), u = rationalVariable k ∨
      u = (rationalVariable k)⁻¹ → IsUnramifiedCharacter χ →
    ∃ y ∈ integralClosureOver u, ∀ σ : fixingGroupOverT s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def ArtinSchreierDifferenceReduction : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s :
    Set (algClosureRatFunc k)), s.Finite →
  ∃ v : Finset (algClosureRatFunc k), ∀ y ∈ integralClosureOver (rationalVariable k), ∀ y' ∈ integralClosureOver (rationalVariable k)⁻¹,
    (∀ σ ∈ fixingGroupOverT s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ integralClosureOver (rationalVariable k),
        ∃ a' ∈ integralClosureOver (rationalVariable k)⁻¹,
      (∀ σ ∈ fixingGroupOverT s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (algClosureRatFunc k)) (v : Set (algClosureRatFunc k))

def BoundedCharacterImage : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (algClosureRatFunc k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : fixingGroupOverT s →* M), (∀ σ, χ σ ^ p = 1) → IsUnramifiedCharacter χ →
    (Set.range χ).encard ≤ r

def FrobeniusTwistedPlaces : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (algClosureRatFunc k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → algClosureRatFunc k) (O : Fin N → ValuationSubring (algClosureRatFunc k))
    (φ : Fin N → algClosureRatFunc k ≃ₐ[k] algClosureRatFunc k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ integralClosureOver (rationalVariable k), y ∈ O i) ∧ rationalVariable k - a i ∈ (O i).nonunits ∧
          (∀ x ∈ insert (rationalVariable k) s, φ i x = x) ∧
        AgreeModMaximal (O i) (φ i) (· ^ Fintype.card k ^ m)

def ArtinSchreierLiftReduction : Prop := GaloisActsTransitivelyOnLifts → ValuationAtMaximalIdeal → ArtinSchreierIntegralSolution
def CharacterBoundReduction : Prop := IntegralAtZeroAndInftyConstant → ArtinSchreierIntegralSolution →
    ArtinSchreierDifferenceReduction → BoundedCharacterImage
def FrobeniusPlacesReduction : Prop := GaloisActsTransitivelyOnLifts → ValuationAtMaximalIdeal → FrobeniusTwistedPlaces

end ArithmeticCore.AbelianHeights2.ArtinSchreier
