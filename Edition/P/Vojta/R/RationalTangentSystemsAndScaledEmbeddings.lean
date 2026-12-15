/- Reading edition
Defines rational tangent systems, their size and height measures, and scaled embeddings
with implicit directional derivatives and determinants of logarithmic derivatives.
-/

import P.Vojta.E.EffectivePointModelRequirements
import P.Arithmetic.T.TangentHeightAndRootInvariantStatements

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial StatementData ArithmeticCore.V.Vojta ArithmeticCore.One
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

structure RationalPolynomialData (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] RationalPolynomialData.fintype

namespace RationalPolynomialData
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : RationalPolynomialData σ r)

def Size2 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded2 g (𝓛.R i)) ∧ ∀ i, Bounded2 g (𝓛.ρ i)

def parameterHeight : ℝ := 1 + ∑ k, ht (𝓛.c k)

end RationalPolynomialData

variable (a : ℕ) (G : ℕ → ℕ)

end ArithmeticCore.V.FourPointHypotheses

end

end

section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.AbcCriteria (placeNorm)
open Fintype (card)

structure ScaledEmbedding (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace ScaledEmbedding
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def residueRatio (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * evalCoeffPoly c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - evalCoeffPoly c t ϑ (Polynomial.derivative f) * d 𝒮.W / evalCoeffPoly c t ϑ
      (Polynomial.derivative 𝒮.W)

def directionalLogDeriv2 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.residueRatio c t ϑ z (𝒮.A l) / evalCoeffPoly c t ϑ (𝒮.A l) - 𝒮.residueRatio c t ϑ z 𝒮.B / evalCoeffPoly c t ϑ 𝒮.B

def minor3 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.directionalLogDeriv2 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end ScaledEmbedding

variable (a : ℕ) (G : ℕ → ℕ)

end ArithmeticCore.V.FourPointHypotheses

end

end
