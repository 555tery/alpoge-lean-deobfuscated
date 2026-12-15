/- Reading edition
Defines weighted equations and a bounded Witt coordinate polynomial with nonzero
evaluation, then formulates its implication for explicit heights of S-integral first
coordinates.
-/

import P.Arithmetic.F.FrobeniusLiftProjectorAssembly
import P.Arithmetic.H.HeightBoundReductionFramework
import P.Arithmetic.C.CurveDifferentialCongruenceBounds

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open NumberField Polynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials IsDedekindDomain
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (depthTwo wittConstCoeff scaledPrimeThreshold)

section
variable {R : Type} [CommRing R]
structure RectangleRepresentation (a N : ℕ) (G : R[X][X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  wt : ∀ i, (G.coeff i).natDegree ≤ a * (N - i)
def norm2 (G H : R[X][X]) : R[X] := Algebra.norm R[X] (AdjoinRoot.mk G H)
def weightedHomogenize (a N : ℕ) (G : R[X][X]) : MvPolynomial (Fin 3) R :=
  G.sum fun i c => c.sum fun j k => MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
    MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j))
def rho2 (a N : ℕ) (G : R[X][X]) (m0 : R) : Fin 2 → MvPolynomial (Fin 5) R :=
  ![MvPolynomial.rename ![(0 : Fin 5), 1, 2] (weightedHomogenize a N G),
    MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2]
end

structure MonicRelationDegreeConditions {K : Type} [Field K] (a N l : ℕ) (G : K[X][X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  shape : RectangleRepresentation a N G
  ne : norm2 G (derivative G) ≠ 0
  R : ∀ h : K[X], h ∣ norm2 G (derivative G) → h ∣ norm2 G ((l : K[X][X]) * derivative G - D.coeffwiseDerivative2 G) →
    h.natDegree + N < (norm2 G (derivative G)).natDegree

def baseMultiplicity (a N : ℕ) : ℕ := 16 * a * N ^ 2
def degreeBound17 (a N : ℕ) : ℕ := baseMultiplicity a N * (a * N * (N - 1) + a + 2) + 2 * a * (N - 1)
def combinedStageValue (a N : ℕ) : ℕ := baseMultiplicity a N * (a * N * (N - 1)) + degreeBound17 a N
def hCompat8 (a N : ℕ) : ℕ := 300 * a ^ 2 * N ^ 5
def wt (a N : ℕ) : Fin 5 → ℝ := ![1, a, 1 / (2 * N), 1, 1]

def hasWittAuxiliaryPolynomial (a N p : ℕ) [Fact p.Prime] (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 :
    WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) : Prop :=
  ∃ P : CoordPolynomial (PrimeFieldClosure p) depthTwo, P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1
      (hCompat8 a N) ∧ P ∈ weightAtMost p depthTwo (PrimeFieldClosure p) (wt a N) (combinedStageValue a N) ∧
    P ∈ (Submodule.span (PrimeFieldClosure p) {wittFrobeniusSubstitution p depthTwo (PrimeFieldClosure p)
        (MvPolynomial.X 0) ^ (combinedStageValue a N + 1)} ⊔
        relationSpace p (PrimeFieldClosure p) 2 (hCompat8 a N)
          (fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo (PrimeFieldClosure p))
              (rho2 a N G m0 q))) *
      weightAtMost p depthTwo (PrimeFieldClosure p) 1 (hCompat8 a N) ∧
    ev (PrimeFieldClosure p) depthTwo ζ P ≠ 0

structure Good (a N l p : ℕ) [Fact p.Prime] (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 : WittVector p (PrimeFieldClosure p))
    (ζ : Fin 5 → WittVector p (PrimeFieldClosure p)) : Prop where
  shape : RectangleRepresentation a N G
  data : MonicRelationDegreeConditions a N l (G.map (mapRingHom wittConstCoeff))
  exists_torsion_mul_eval_ne_zero : Irreducible (G.map (mapRingHom (wittConstCoeff (p := p) (K := PrimeFieldClosure p))))
  additional_joint_input_proof : (norm2 (G.map (mapRingHom wittConstCoeff)) (derivative (G.map (mapRingHom wittConstCoeff)))).eval
    (wittConstCoeff (ζ 0) / wittConstCoeff (ζ 2) ^ (2 * N)) ≠ 0
  x0 : wittConstCoeff (ζ 0) ≠ 0
  w0 : wittConstCoeff (ζ 2) ≠ 0
  m0' : wittConstCoeff m0 ≠ 0
  rel : ∀ q, MvPolynomial.eval ζ (rho2 a N G m0 q) = 0

def AuxPolynomialModPStatement : Prop := ∀ (a N l p : ℕ) [Fact p.Prime], hCompat8 a N < p →
  ∀ (G : (WittVector p (PrimeFieldClosure p))[X][X]) (m0 : WittVector p (PrimeFieldClosure p)) (ζ : Fin 5 →
      WittVector p (PrimeFieldClosure p)),
    Good a N l p G m0 ζ → hasWittAuxiliaryPolynomial a N p G m0 ζ

def coefficientHeightSum2 {F : Type} [Field F] [NumberField F] (G : F[X][X]) : ℝ := ∑ i ∈ G.support,
    D.univariateCoeffHeightSum (G.coeff i)

def SIntegralPointHeightBound : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F), Module.finrank ℚ F = d → MonicRelationDegreeConditions a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → D.evalBivariate8 G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    StatementData.ht t ≤ (30 * a * N ^ 2 * d : ℝ) ^ (17 * 10 ^ 7 * d) *
        (1 + coefficientHeightSum2 G + Real.log (l + 1) + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
      (30 * a * N ^ 2 * d : ℝ) ^ (31 * 10 ^ 14 * d)
def heightBoundFromWittAuxiliary : Prop := AuxPolynomialModPStatement → SIntegralPointHeightBound

end ArithmeticCore.EffectiveDiophantineBounds
