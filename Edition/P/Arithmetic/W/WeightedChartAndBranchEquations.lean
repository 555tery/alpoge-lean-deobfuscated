/- Reading edition
Defines weighted chart indices, polynomial coefficient parameters, chart transition and
covering conditions, and branch identities involving a monic polynomial and distinct
values.
-/

module
public import P.Arithmetic.B.BivariateOperatorsAndCoefficientIndices
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

structure RectangleRepresentation : Type 1 where
  g : ℕ
  two_le : 2 ≤ g
  Γ : Type
  [coeffDecidableEq : Fintype Γ]
  base : Fin 2 → Γ
  coefficientSpace : Type
  [coeffFintype : Fintype coefficientSpace]
  wt : coefficientSpace → ℕ
  weight_pos3 : ∀ s, 0 < wt s
  s : Γ → Fin 3 → coefficientSpace
  sectionWeight : ∀ c j, wt (s c j) = 4
  inf : Fin 2 → coefficientSpace
  infWeight : ∀ j, wt (inf j) = 40

attribute [instance] RectangleRepresentation.coeffDecidableEq RectangleRepresentation.coeffFintype

namespace RectangleRepresentation

variable (σ : RectangleRepresentation)

def chartDegree2 : ℕ := 8 * σ.g - 8

abbrev baseChart : σ.Γ := σ.base 0

section EvaluationInput

variable {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.coefficientSpace → R[X][Y])

def evalHomogenizedNumerator (c : σ.Γ) (d : ℕ) (q : R[X][Y]) : R[X][Y] :=
  homogeneousEval4 d q (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))

def homogenizedDerivative (c : σ.Γ) : R[X][Y] :=
  σ.evalHomogenizedNumerator N c (σ.chartDegree2 - 1) (derivative (G c))

def chartTransitionOperator (c : σ.Γ) : R[X][Y] :=
  weightedCurveOperator (G σ.baseChart) (N (σ.s c 0)) (N (σ.s c 1))

def IsChartTransition (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) : Prop :=
  G σ.baseChart ∣ u * (N (σ.s c 0) ^ (σ.chartDegree2 + 2) * σ.homogenizedDerivative G N c ^ σ.chartDegree2) ^ k -
    σ.evalHomogenizedNumerator N c (k * σ.chartDegree2 ^ 2) u' *
      (σ.chartTransitionOperator G N c * derivative (G σ.baseChart) ^ (σ.chartDegree2 - 1)) ^ k

def infinityCoverCondition : Prop :=
  G σ.baseChart ∣ N (σ.s (σ.base 1) 0) ^ 19 - (N (σ.inf 0) * N (σ.s σ.baseChart 0) ^ 9 +
    N (σ.inf 1) * (N (σ.s σ.baseChart 0) ^ 8 * derivative (G σ.baseChart) ^ (4 * σ.chartDegree2)))

end EvaluationInput

inductive ChartParameterIndex : Type
  | eqn (c : σ.Γ) (q : BivariateCoeffIndex σ.chartDegree2)
  | num (c : σ.Γ) (s : σ.coefficientSpace) (q : BivariateCoeffIndex (σ.wt s * σ.chartDegree2 ^ 2))
  | unit (c : σ.Γ) (q : BivariateCoeffIndex (σ.chartDegree2 + 8))
  | cover (b : Fin 2) (j : Fin 3) (b' : Fin 2) (q : BivariateCoeffIndex (3 * σ.chartDegree2 + 1))
  | irred (c : σ.Γ) (a : Fin (σ.chartDegree2 + 1) × Fin (σ.chartDegree2 - 1)) (q : BivariateCoeffIndex (4 * σ.chartDegree2))
  | nonzero (c : σ.Γ) (q : BivariateCoeffIndex (4 * σ.chartDegree2 ^ 3))

instance : Finite σ.ChartParameterIndex := by
  have : ∀ d, Finite (BivariateCoeffIndex d) := fun _ => inferInstance
  have : Finite σ.Γ := inferInstance
  have : Finite σ.coefficientSpace := inferInstance
  have : ∀ n, Finite (Fin n) := inferInstance
  refine @Finite.of_equiv _ _ ?_ (proxy_equiv% σ.ChartParameterIndex)
  infer_instance

variable {σ} {R : Type} [CommRing R] (x : σ.ChartParameterIndex → R)

def equation2 (c : σ.Γ) : R[X][Y] := monicBivariateOfCoeffs fun q => x (.eqn c q)

def chartNumerator (c : σ.Γ) (s : σ.coefficientSpace) : R[X][Y] := bivariateOfCoeffs2 fun q => x (.num c s q)

abbrev baseNumerator (s : σ.coefficientSpace) : R[X][Y] := chartNumerator x σ.baseChart s

abbrev baseEquation : R[X][Y] := equation2 x σ.baseChart

def unitWitness (c : σ.Γ) : R[X][Y] := bivariateOfCoeffs2 fun q => x (.unit c q)

def coverWitness (b : Fin 2) (j : Fin 3) (b' : Fin 2) : R[X][Y] := bivariateOfCoeffs2 fun q => x (.cover b j b' q)

structure Core : Prop where
  irred : ∀ c, IsCoefficientDual (fun a q => x (.irred c a q)) fun a =>
    weightedCurveOperator (equation2 x c) (derivative (equation2 x c)) (bivariateMonomial R σ.chartDegree2 a) %ₘ equation2 x c
  unit : ∀ c, equation2 x c ∣
    chartNumerator x c (σ.s c 0) * unitWitness x c - derivative (equation2 x c) ^ (4 * σ.chartDegree2 + 1)
  nonzero : ∀ c, IsCoefficientDual (fun (_ : Unit) q => x (.nonzero c q)) fun _ =>
    (baseNumerator x (σ.s c 0) * σ.homogenizedDerivative (equation2 x) (baseNumerator x) c) %ₘ baseEquation x
  hDividesDiff : baseEquation x ∣ baseNumerator x (σ.s σ.baseChart 1) - C X * baseNumerator x (σ.s σ.baseChart 0)
  scaledFamily : baseEquation x ∣ baseNumerator x (σ.s σ.baseChart 2) - Y * baseNumerator x (σ.s σ.baseChart 0)
  eqn : ∀ c, baseEquation x ∣ σ.evalHomogenizedNumerator (baseNumerator x) c σ.chartDegree2 (equation2 x c)
  transition : ∀ c s, σ.IsChartTransition (equation2 x) (baseNumerator x) c (σ.wt s) (baseNumerator x s) (chartNumerator x c s)
  cover : ∀ b j, baseEquation x ∣ baseNumerator x (σ.s (σ.base b) j) ^ (4 * σ.chartDegree2 + 1) -
    ∑ b', σ.evalHomogenizedNumerator (baseNumerator x) (σ.base b') (3 * σ.chartDegree2 + 1) (coverWitness x b j b') *
      (baseNumerator x (σ.s (σ.base b') 0) * σ.homogenizedDerivative (equation2 x) (baseNumerator x) (σ.base b'))
  inf : σ.infinityCoverCondition (equation2 x) (baseNumerator x)

def IsNumeratorRemainderDual {α : Type} [DecidableEq α] {d : ℕ} (f : α → σ.coefficientSpace) (L : α → BivariateCoeffIndex d → R) : Prop :=
  IsCoefficientDual L fun a => baseNumerator x (f a) %ₘ baseEquation x

end RectangleRepresentation

structure BranchSetup (σ : RectangleRepresentation) : Type where
  r : ℕ
  d : ℕ
  d_pos : 0 < d
  m : ℕ
  M : ℕ
  eta : σ.coefficientSpace
  wtEta : σ.wt eta + 1 = 4 * m
  top : Fin r → Fin (σ.chartDegree2 * d) → σ.coefficientSpace
  bot : Fin r → Fin (σ.chartDegree2 * d) → σ.coefficientSpace
  eq_zero_of_large_weight : ∀ i e, σ.wt (bot i e) = σ.wt (top i e) + (e.val + 1) * σ.wt eta
  mid2 : Fin r → σ.coefficientSpace
  wtMid : ∀ i, σ.wt (mid2 i) = 4 * M
  inner2 : Fin r → Fin (σ.chartDegree2 * d) → σ.coefficientSpace
  wtSum : ∀ i e, σ.wt (inner2 i e) + σ.wt (top i e) + σ.wt (bot i e) = 4 * M

namespace BranchSetup

variable {σ : RectangleRepresentation} (β : BranchSetup σ)

inductive BranchParameterIndex : Type
  | coeff (j : Fin β.d)
  | value (i : Fin β.r)
  | inverse (i j : Fin β.r)

instance : Finite β.BranchParameterIndex := Finite.of_equiv _ (proxy_equiv% β.BranchParameterIndex)

variable {R : Type} [CommRing R]

structure BranchIdentities (G : R[X][Y]) (N : σ.coefficientSpace → R[X][Y]) (π : R[X]) (a : Fin β.r → R) : Prop where
  eta : G ∣ (∏ i, C (π - C (a i))) * N (σ.s σ.baseChart 0) ^ β.m -
    N β.eta * (C (derivative π) * derivative G ^ σ.chartDegree2)
  factor : ∀ i e, G ∣ C (π - C (a i)) * N (β.bot i e) - N (β.top i e) * N β.eta ^ (e.val + 1)
  hCoeffDvd2 : ∀ i, G ∣ N (σ.s σ.baseChart 0) ^ β.M -
    (C (π - C (a i)) * N (β.mid2 i) + ∑ e, N (β.inner2 i e) * (N (β.top i e) * N (β.bot i e)))

variable {β} (y : β.BranchParameterIndex → R)

def branchPolynomial : R[X] := X ^ β.d + ∑ j : Fin β.d, monomial j.val (y (.coeff j))

def branchValue (i : Fin β.r) : R := y (.value i)

structure BranchParameterConditions (x : σ.ChartParameterIndex → R) : Prop where
  identities : β.BranchIdentities (RectangleRepresentation.baseEquation x) (RectangleRepresentation.baseNumerator x) (branchPolynomial y) (branchValue y)
  inverse : ∀ i j, i ≠ j → (branchValue y i - branchValue y j) * y (.inverse i j) = 1

end BranchSetup

end ArithmeticCore.FrobeniusProjectiveFiltration
