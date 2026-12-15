/- Reading edition
Defines polynomial reductions, a differential operator, auxiliary linear polynomials and
weighted divisibility conditions for constructing annihilating polynomials in two Witt
coordinates.
-/

module
public import P.Roth.W.WeightedAuxiliaryPolynomialExistence

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section
variable (p : ℕ)

def depthTwoCoordIdx (i j : Fin 2) : CoordIndex binaryDepthTwo := ⟨(i, (j : ℕ)), j.isLt⟩

def frobeniusDifferenceQuotient (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def weightedBinomial (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def weightedExponentPairCount (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q =>
    a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev ResidueFieldClosure : Type := PrimeCoordinates.PrimeFieldClosure p
abbrev BivariatePolynomial : Type := MvPolynomial (Fin 2) (ResidueFieldClosure p)
abbrev AuxiliaryPolynomial2 : Type := Polynomial (BivariatePolynomial p)

def reducePolynomial (Φ : MvPolynomial (Fin 2) ℤ) : BivariatePolynomial p := map (Int.castRingHom (ResidueFieldClosure p)) Φ

def reducedFrobeniusQuotient (Φ : MvPolynomial (Fin 2) ℤ) : BivariatePolynomial p :=
    map (Int.castRingHom (ResidueFieldClosure p)) (frobeniusDifferenceQuotient p Φ)

def HasGoodReduction3 (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (reducePolynomial p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : BivariatePolynomial p) ∣ reducePolynomial p Φ ∧
      ¬ (X 1 : BivariatePolynomial p) ∣ reducePolynomial p Φ))

def lo : BivariatePolynomial p →ₐ[ResidueFieldClosure p] CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo :=
    rename fun i => depthTwoCoordIdx i 0

def weightedWittMinor (a b : ℕ) : CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo :=
  C (b : ResidueFieldClosure p) * X (depthTwoCoordIdx 1 0) ^ p * X (depthTwoCoordIdx 0 1) - C (a :
      ResidueFieldClosure p) * X (depthTwoCoordIdx 0 0) ^ p * X (depthTwoCoordIdx 1 1)

def copyIndex (a b : ℕ) : AuxiliaryPolynomial2 p →+* CoordPolynomial (ResidueFieldClosure p) binaryDepthTwo :=
    Polynomial.eval₂RingHom (lo p).toRingHom (weightedWittMinor p a b)

def evalAuxiliaryAtIntegerWittPoint (a b : ℕ) (x : Fin 2 → ℤ) (f : AuxiliaryPolynomial2 p) : ResidueFieldClosure p :=
    ev (ResidueFieldClosure p) binaryDepthTwo (integerWittPoint p (ResidueFieldClosure p) x) (copyIndex p a b f)

def twistedDerivative (b : ℕ) (f : AuxiliaryPolynomial2 p) : AuxiliaryPolynomial2 p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : ResidueFieldClosure p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def firstAuxiliaryLinear (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxiliaryPolynomial2 p :=
  Polynomial.C (pderiv 0 (reducePolynomial p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : ResidueFieldClosure p) *
      X 1 ^ p * reducedFrobeniusQuotient p Ψ)

def secondAuxiliaryLinear (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxiliaryPolynomial2 p :=
  -(Polynomial.C (pderiv 1 (reducePolynomial p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a :
      ResidueFieldClosure p) * X 0 ^ p * reducedFrobeniusQuotient p Ψ)

def reducedDirectionalDerivative (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : BivariatePolynomial p :=
  C (algebraMap (ZMod p) (ResidueFieldClosure p) l) * pderiv 0 (reducePolynomial p Ψ) + C (algebraMap (ZMod p)
      (ResidueFieldClosure p) m) * pderiv 1 (reducePolynomial p Ψ)

def directionalAuxiliaryLinear (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : AuxiliaryPolynomial2 p :=
  Polynomial.C (C (algebraMap (ZMod p) (ResidueFieldClosure p) l)) * firstAuxiliaryLinear p b Ψ - Polynomial.C
      (C (algebraMap (ZMod p) (ResidueFieldClosure p) m)) * secondAuxiliaryLinear p a Ψ

def IsWeightedHomogeneousInAuxiliary (a b E : ℕ) (f : AuxiliaryPolynomial2 p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def HasDivisibleExpansion (a b : ℕ) (h : BivariatePolynomial p) (om : AuxiliaryPolynomial2 p) (r : ℕ) (Q :
    AuxiliaryPolynomial2 p) : Prop :=
  ∃ (s : BivariatePolynomial p) (w n : ℕ) (c : ℕ → BivariatePolynomial p), s.IsWeightedHomogeneous
      (ArithmeticCore.Roth2.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def IsAdmissibleLinearPolynomial (a b : ℕ) (h : BivariatePolynomial p) (om : AuxiliaryPolynomial2 p) : Prop :=
  ∃ (u v g : BivariatePolynomial p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (ArithmeticCore.Roth2.wt a b) w ∧ IsRelPrime u h ∧ twistedDerivative p b om = Polynomial.C (h ^ (p - 1) * g)

def twistedDerivativeCoeffMatrix (b T : ℕ) (Q : AuxiliaryPolynomial2 p) : Matrix (Fin (T + 1)) (Fin (T + 1))
    (BivariatePolynomial p) := fun k j => ((twistedDerivative p b)^[k] Q).coeff j

end

end ArithmeticCore.Roth2.MonicPolynomialData
