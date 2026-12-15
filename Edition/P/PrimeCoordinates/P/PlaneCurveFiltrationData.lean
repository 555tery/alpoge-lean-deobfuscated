/- Reading edition
Defines homogeneous substitution matrices, linear and quadratic moment deficits, and
filtration data indexed by a finite projective plane. Constructs the corresponding
submodule intersections, fibers and jets.
-/

module

public import P.PrimeCoordinates.S.SupportFiberLimitAdditivity
public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev WittMultiIndex (n : ℕ) : Type := ↥(Finset.piAntidiag (Finset.univ : Finset (Fin 3)) n)
def homogeneousSubstitutionMatrix (g : Matrix (Fin 3) (Fin 3) K) (n : ℕ) : Matrix (WittMultiIndex n) (WittMultiIndex n) K := fun m m' =>
  (∏ r, (∑ i, MvPolynomial.C (g r i) * MvPolynomial.X i) ^ m'.1 r : MvPolynomial (Fin 3) K).coeff
    (Finsupp.equivFunOnFinite.symm m.1)
def transformedStepSubmodule (g : Matrix (Fin 3) (Fin 3) K) (z : M.F) (R n : ℕ) : M.Sub (WittMultiIndex n) :=
  (productSub fun m : WittMultiIndex n => z.step (R - m.1 0)).map (homogeneousSubstitutionMatrix g n)
def linearMomentDeficit (x : M.F) (c : ℝ) : ℝ := c * M.mass2 - x.mean2
def quadraticMomentDeficit (x : M.F) (c : ℝ) : ℝ := (norm2 x ^ 2 - (2 * c - 1) * x.mean2 + c * (c - 1) * M.mass2) / 2

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
def lineChartMatrix2 (j : OnePoint (ZMod p)) (a : ZMod p) : Matrix (Fin 3) (Fin 3) K :=
  j.elim !![algebraMap _ K a, 0, 1; 1, 0, 0; 0, 1, 0] fun s => !![algebraMap _ K a, 1, algebraMap _ K s; 1, 0, 0; 0, 0, 1]
def primeFieldProjectivePoints (K : Type) [Field K] [Algebra (ZMod p) K] : Finset (OnePoint K) := Finset.univ.map (embed2 p)
def extendProjectiveFamily (y : OnePoint (ZMod p) → M.F) : OnePoint K → M.F := fun v => y (Function.invFun (embed2 p) v)
variable {p}
def parallelLineFamily (z₀ : M.F) (z : OnePoint (ZMod p) → ZMod p → M.F) (j : OnePoint (ZMod p)) : OnePoint K → M.F :=
  extendProjectiveFamily p fun t => t.elim z₀ (z j)
def incidentLineFamily (z : OnePoint (ZMod p) → ZMod p → M.F) (a b : ZMod p) : OnePoint K → M.F :=
  extendProjectiveFamily p fun t => t.elim (z OnePoint.infty b) fun s => z s (a + s * b)

variable (p) in
structure planeCurveHeightBound (M : FiniteRankModel.{0} K) where
  c : CellDecomposition M
  z : OnePoint (ZMod p) → ZMod p → M.F
  int : ∀ j a, IsIntegerStep (z j a) c.R
namespace planeCurveHeightBound
variable (P : planeCurveHeightBound p M)
def E (n : ℕ) : M.Sub (WittMultiIndex n) := transformedStepSubmodule 1 P.c.z P.c.R n ⊓ ⨅ j, ⨅ a, transformedStepSubmodule (lineChartMatrix2 p j a) (P.z j a) P.c.R n
variable [Infinite K]
def parallelLineFiber (j : OnePoint (ZMod p)) : M.F := truncatedSupportFiber (primeFieldProjectivePoints p K) (parallelLineFamily P.c.z P.z j) P.c.R OnePoint.infty
def incidentLineFiber (a b : ZMod p) : M.F := truncatedSupportFiber (primeFieldProjectivePoints p K) (incidentLineFamily P.z a b) P.c.R OnePoint.infty
def H (j : OnePoint (ZMod p)) : M.F := (chartSupportData (primeFieldProjectivePoints p K) (parallelLineFamily P.c.z P.z j) P.c.R).supportFiltration.gradedJetSpace
  (chartMatrix OnePoint.infty) (by rw [det_chartMatrix]; exact one_ne_zero) P.c
def signedCoordinateSum : M.F := truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p P.H) ((p + 1) * P.c.R) OnePoint.infty ⊞₂ (p : ℝ≥0) • P.c.z'
end planeCurveHeightBound
end AuxiliaryTheory.PrimeCoordinates
