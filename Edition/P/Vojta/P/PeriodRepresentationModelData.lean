/- Reading edition
Defines evaluation of integer polynomials at parameters and variables, vanishing on an
ideal, small auxiliary polynomials, period representation data, simple-root conditions,
Witt dual coordinate conditions, and model relation properties.
-/

import P.Vojta.D.DerivationTransferStatements
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs

section

noncomputable section
namespace ArithmeticCore.V
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module StatementData
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def evalParamsVars {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def evalCoeffPoly {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (evalParamsVars c x) Θ

def VanishesOnIdeal {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop :=
  ∀ g ∈ I, aeval c g = 0

def HasBoundedRelation {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def negLogPlaceSum {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F,
        Real.log (w (β (b w))))

structure PeriodRepresentation (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace PeriodRepresentation
variable {γ σ ν ζ φ : Type} (𝒜 : PeriodRepresentation γ (σ ⊕ ν) ζ φ)

def Unramified2 (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  VanishesOnIdeal I c → evalParamsVars c x 𝒜.D ≠ 0 → evalCoeffPoly c x Θ 𝒜.W = 0 →
      evalCoeffPoly c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def CoordDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p)) (f : φ)
    (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ =>
        n) (R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (σ ⊕ ν) S)
      (Θ β : WittVector p S)
    (Z : CoordinateFamily p ζ S), let c' := fun g => WittVector.map (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S) (c g)
    (evalParamsVars c' x 𝒜.D).coeff 0 ≠ 0 → evalCoeffPoly c' x Θ 𝒜.W = 0 →
    (∀ i, evalParamsVars c' x 𝒜.D * Z i = evalCoeffPoly c' x Θ (𝒜.z f i)) → evalParamsVars c' x 𝒜.D * β =
        evalCoeffPoly c' x Θ (𝒜.β f) →
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
        β.coeff 0 ^ p ^ (n - 1) * ev (PrimeCoordinates.PrimeFieldClosure p) _ Z R

def HasBoundedCoordDualDecomposition (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (PrimeCoordinates.PrimeFieldClosure p), VanishesOnIdeal I c →
    ∃ (m : ℕ) (Q A : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : σ => n)
        (R : Fin m → φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ζ => n)
      (h : MvPolynomial σ (PrimeCoordinates.PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ wittFrobeniusSubstitution p _ _ h = ∑ i,
          A i * Q i ∧
      ∀ i, A i ∈ weightAtMost p _ _ 1 k ∧ ∀ f, R i f ∈ weightAtMost p _ _ 1 k ∧ 𝒜.CoordDual p n c f (Q i) (R i f)

end PeriodRepresentation

def ModelRelationsHold {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), VanishesOnIdeal I c →
    IsUnit (evalParamsVars c T 𝓜.dl) → evalCoeffPoly c T Θ 𝓜.W = 0 →
        (∀ f, evalParamsVars c T 𝓜.dl * v f = evalCoeffPoly c T Θ (𝓜.el f)) →
    IsUnit (evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.twistedBlock 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, evalParamsVars c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * evalParamsVars c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * evalParamsVars c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.twistedBlock β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.twistedBlock (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def HasCoordinateWitnesses {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      VanishesOnIdeal I c →
    IsUnit (evalParamsVars c T 𝓜.dl) → evalCoeffPoly c T Θ 𝓜.W = 0 →
        (∀ f, evalParamsVars c T 𝓜.dl * v f = evalCoeffPoly c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * evalParamsVars c T 𝓜.dl = 1 ∧
        v e * evalCoeffPoly c T Θ (Polynomial.derivative 𝓜.W) = 1

end ArithmeticCore.V
