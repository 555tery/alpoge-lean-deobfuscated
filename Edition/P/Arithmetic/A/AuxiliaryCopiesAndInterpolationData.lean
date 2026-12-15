/- Reading edition
Defines replicated Witt variables and relations, the auxiliary Witt pair, interpolated
polynomial products and the exponents and weight bounds used in their decomposition.
-/

import P.Arithmetic.H.HeightConductorEliminationFramework

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

abbrev auxVarDepth (r m : ℕ) : AuxVar2 r → ℕ := fun _ => m + 1
abbrev copiedAuxVarDepth (d r m : ℕ) : AuxVar2 r × Fin d → ℕ := fun _ => m + 1

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def wittRelationValues2 : CoordinateFamily p (Fin 7) (CoordPolynomial K (auxVarDepth r m)) := fun j =>
    aeval (wittVariables p (auxVarDepth r m) K) (rel r j)
def copiedWittRelations : CoordinateFamily p (Fin 7 × Fin d) (CoordPolynomial K (copiedAuxVarDepth d r m)) :=
  fun x => aeval (fun y => wittVariables p (copiedAuxVarDepth d r m) K (y, x.2)) (rel r x.1)
def auxRelationSpace (k : ℕ) : Submodule K (CoordPolynomial K (auxVarDepth r m)) := relationSpace p K (m +
    1) k (wittRelationValues2 p K r m)
def copiedRelationSpace (k : ℕ) : Submodule K (CoordPolynomial K (copiedAuxVarDepth d r m)) :=
    relationSpace p K (m + 1) k (copiedWittRelations p K d r m)
def wittCoordinateInclusion (i : Fin d) : CoordPolynomial K (auxVarDepth r m) →ₐ[K] CoordPolynomial K (copiedAuxVarDepth d r m) :=
  ev (p := p) K (auxVarDepth r m) (fun y => wittVariables p (copiedAuxVarDepth d r m) K (y, i))
def auxiliaryWittPair : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)) :=
  ![wittVariables p (auxVarDepth r m) K AuxVar2.unitA ^ r * wittVariables p (auxVarDepth r m) K AuxVar2.prodA,
      wittVariables p (auxVarDepth r m) K AuxVar2.unitB ^ r * wittVariables p
      (auxVarDepth r m) K AuxVar2.base_specialization]
def frobeniusLiftVar (y : AuxVar2 r) : CoordPolynomial K (auxVarDepth r m) := wittFrobeniusSubstitution p (auxVarDepth r m) K (X y)
end

section
variable (K : Type) [Field K] (d r : ℕ)
def polynomialCopy (h : MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (AuxVar2 r × Fin d) K :=
  aeval ![X (AuxVar2.a, i), X (AuxVar2.c, i) - X (AuxVar2.a, i)] h
def interpolationExponent (κ : ℕ) (i : Fin d) : ℕ := degreeStepFactor d κ ((i : ℕ) + 1)
def auxiliaryMonomial (κ δ : ℕ) (i : Fin d) : MvPolynomial (AuxVar2 r × Fin d) K :=
  X (AuxVar2.c, i) ^ δ * X (AuxVar2.m, i) ^ interpolationExponent d κ i * (∏ i' ∈ Finset.univ.erase i,
      X (AuxVar2.c, i')) ^ interpolationExponent d κ i
def stageProduct2 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) : MvPolynomial (AuxVar2 r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), polynomialCopy K d r h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), auxiliaryMonomial K d r κ δ i
def indexedRelation (j : Fin 7) (i : Fin d) : MvPolynomial (AuxVar2 r × Fin d) K :=
  rename (fun y => (y, i)) (map (Int.castRingHom K) (rel r j))
end

def unitFactorExponent (r s l m : ℕ) : ℕ := baseMultiplicity m * ((r - 1) * l - s * r)
def auxiliaryWeightBound (r s l m : ℕ) : ℕ := 3 * (6 * r ^ 4) * (2 * baseMultiplicity m * (l + s))
def finalCExponent (d κ δ : ℕ) (i : Fin d) : ℕ := δ + ∑ i' ∈ Finset.univ.erase i, interpolationExponent d κ i'
def finalMExponent (d κ : ℕ) (i : Fin d) : ℕ := interpolationExponent d κ i

end ArithmeticCore.A
