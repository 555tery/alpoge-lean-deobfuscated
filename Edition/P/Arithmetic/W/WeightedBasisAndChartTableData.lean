/- Reading edition
Defines weighted basis indices, chart and branch coefficients, and scaled equation and
trace tables with compatibility conditions on selected lines.
-/

module
public import P.Arithmetic.G.GeneratorChangeEquationTraceTables
public import P.Arithmetic.M.MarkedBranchSetsAndLinePolynomials
public import P.Arithmetic.W.WeightedChartAndBranchEquations

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

abbrev PluricanonicalIndex (g : ℕ) : Type := {k : ℕ // k ∈ Finset.Icc 4 (8 * (8 * g - 8) + 2)}

abbrev weightSpaceDimension (g k : ℕ) : ℕ := (2 * k - 1) * (g - 1)

abbrev WeightedBasisIndex (g : ℕ) : Type := Σ k : PluricanonicalIndex g, Fin (weightSpaceDimension g k.1)

abbrev ExtendedBasisIndex (g : ℕ) : Type := WeightedBasisIndex g ⊕ Bool

structure WeightedBasisSetup : Type 1 where
  σ : RectangleRepresentation
  β : BranchSetup σ
  basis : WeightedBasisIndex σ.g → σ.coefficientSpace
  basisWeight : ∀ i, σ.wt (basis i) = i.1.1

namespace WeightedBasisSetup

variable (s : WeightedBasisSetup)

abbrev LineIndex : Type := s.σ.Γ ⊕ MarkedBranchSet (Fin s.β.r)

abbrev traceExponentCount : ℕ := s.σ.chartDegree2 * s.β.d + 1

def lineChart : s.LineIndex → s.σ.Γ := Sum.elim id fun _ => s.σ.baseChart

def lineDegree : s.LineIndex → ℕ := Sum.elim (fun _ => 1) fun _ => s.β.d

def generatorWeight : ExtendedBasisIndex s.σ.g → ℕ := Sum.elim (fun i => i.1.1) fun _ => 0

end WeightedBasisSetup

structure ChartBranchData (s : WeightedBasisSetup) (R : Type) [CommRing R] where
  core : s.σ.ChartParameterIndex → R
  branch : s.β.BranchParameterIndex → R
  left : ∀ k : PluricanonicalIndex s.σ.g, Fin (weightSpaceDimension s.σ.g k.1) → BivariateCoeffIndex (k.1 * s.σ.chartDegree2 ^ 2) → R
  U : R
  invU : R
  q : R
  scale33 : R
  numer3 : s.LineIndex → R[X][Y]
  denom : s.LineIndex → R[X]
  numerator4 : s.LineIndex → R[X]
  degree12 : s.LineIndex → ℕ

namespace ChartBranchData

variable {s : WeightedBasisSetup} {R S : Type} [CommRing R] [CommRing S] (b : ChartBranchData s R)

def filtrationRingMap (f : R →+* S) : ChartBranchData s S where
  core l := f (b.core l)
  branch l := f (b.branch l)
  left k a c := f (b.left k a c)
  U := f b.U
  invU := f b.invU
  q := f b.q
  scale33 := f b.scale33
  numer3 η := (b.numer3 η).map (mapRingHom f)
  denom η := (b.denom η).map f
  numerator4 η := (b.numerator4 η).map f
  degree12 := b.degree12

abbrev equation2 (c : s.σ.Γ) : R[X][Y] := RectangleRepresentation.equation2 b.core c

abbrev chartNumerator (c : s.σ.Γ) (t : s.σ.coefficientSpace) : R[X][Y] := RectangleRepresentation.chartNumerator b.core c t

abbrev value2 (i : Fin s.β.r) : R := BranchSetup.branchValue b.branch i

def ratio_const_of_sq_eq (q : IndexQuadruple (Fin s.β.r)) : R := (b.value2 q.1 - b.value2 q.2.1) * b.branch (.inverse q.2.2.1 q.2.2.2)

def linePolynomial2 : s.LineIndex → R[X] := Sum.elim (fun _ => X) fun _ => BranchSetup.branchPolynomial b.branch

def lineOffset : s.LineIndex → R := Sum.elim (fun _ => 0) fun v => b.value2 v.1.2.1

def lineScale : s.LineIndex → R := Sum.elim (fun _ => 1) fun v => b.value2 v.1.2.2 - b.value2 v.1.2.1

def inverseOffset : s.LineIndex → R := Sum.elim (fun _ => 1) fun v => b.branch (.inverse v.1.2.2 v.1.2.1)

def coordPoly3 (η : s.LineIndex) : R[X] := C (b.inverseOffset η) * (b.linePolynomial2 η - C (b.lineOffset η))

def auxiliaryNumerator2 : s.LineIndex → R[X][Y]
  | .inl c => derivative (b.equation2 c) ^ s.σ.chartDegree2
  | .inr v => C ((markedSetPolynomial b.ratio_const_of_sq_eq v).comp (b.coordPoly3 (.inr v)))

def eventual_base_mem (sc : ExtendedBasisIndex s.σ.g → R) (η : s.LineIndex) : PlaneCoordinateData (ExtendedBasisIndex s.σ.g) R where
  G := b.equation2 (s.lineChart η)
  π := b.linePolynomial2 η
  b := b.lineOffset η
  ρ := b.lineScale η
  leadingCoeff2 := b.inverseOffset η
  D := b.denom η
  num c := C (C (sc c)) * match c with
    | .inl i => b.chartNumerator (s.lineChart η) (s.basis i) * b.numer3 η ^ i.1.1
    | .inr true => b.auxiliaryNumerator2 η
    | .inr false => Y
  wt := s.generatorWeight

structure Valid2 : Prop where
  core : RectangleRepresentation.Core b.core
  branch : BranchSetup.BranchParameterConditions b.branch b.core
  independent : ∀ k, RectangleRepresentation.IsNumeratorRemainderDual b.core (fun a => s.basis ⟨k, a⟩) (b.left k)
  mulInvU : b.U * b.invU = 1
  mulInvQ : b.q * b.scale33 = 1
  nonzero : ∀ η, MulCoeffOne (b.degree12 η) (b.numerator4 η) (b.denom η)
  numer3 : ∀ η, b.equation2 (s.lineChart η) ∣
    b.numer3 η * (derivative (b.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 * C (derivative (b.linePolynomial2 η))) -
      C (C (b.lineScale η)) * b.auxiliaryNumerator2 η * C ((b.denom η).comp (b.coordPoly3 η))

end ChartBranchData

structure LineSelection (s : WeightedBasisSetup) (φ : Type) where
  lines : φ → Set s.LineIndex
  ε : φ → ℕ
  epsilon_le_one_hundredth : ∀ f, ε f ≤ 1
  A : ℕ

structure ScaledChartTables (s : WeightedBasisSetup) (φ : Type) (R : Type) [CommRing R] where
  scale : φ → ExtendedBasisIndex s.σ.g → R
  table : φ → s.LineIndex → EquationTraceTable (ExtendedBasisIndex s.σ.g) s.traceExponentCount R

namespace ScaledChartTables

variable {s : WeightedBasisSetup} {φ R S : Type} [CommRing R] [CommRing S] (t : ScaledChartTables s φ R)

def filtrationRingMap (f : R →+* S) : ScaledChartTables s φ S where
  scale c i := f (t.scale c i)
  table c η := (t.table c η).filtrationRingMap f

def Valid2 (c : LineSelection s φ) (b : ChartBranchData s R) : Prop :=
  ∀ f, ∀ η ∈ c.lines f, (t.table f η).TableCompatibility (b.eventual_base_mem (t.scale f) η) s.σ.chartDegree2 (s.lineDegree η)

def selectiveStack (c : LineSelection s φ) (b : ChartBranchData s R) (f : φ) : Set R :=
  insert (b.scale33 ^ c.ε f) (⋃ η ∈ c.lines f, (t.table f η).constraintCoeffs)

end ScaledChartTables

end ArithmeticCore.FrobeniusProjectiveFiltration
