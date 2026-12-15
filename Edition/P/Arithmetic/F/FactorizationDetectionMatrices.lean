/- Reading edition
Defines coefficient matrices for differential relations and syzygies, then formulates rank
criteria, factorization witnesses, characteristic zero rigidity and entry height bounds.
-/

import P.Arithmetic.H.HeightBoundReductionFramework
import P.Arithmetic.W.WeightedCurveDifferentialStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def bidegreeAtMost (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def innerDerivative2 (u : R[X][X]) : R[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def curveDerivation (G u : R[X][X]) : R[X][X] := derivative G * innerDerivative2 u - innerDerivative2 G * derivative u

def dehomogenizeCoefficients (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

def bidegreeIndex (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def bivariateMonomial2 (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def bivariateCoeff2 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

def derivationNumerator (G u : R[X][X]) : R[X][X] := derivative G * curveDerivation G u - u * curveDerivation G (derivative G)

def differentialColumnCount (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)

def syzygyColumnCount (a N : ℕ) : ℕ := (N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)

def differentialMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((3 * N + 1) * (3 * a * N + 1))) (Fin (differentialColumnCount a N)) R := fun o c =>
  bivariateCoeff2 (Fin.addCases (motive := fun _ => R[X][X]) (fun idx3 => derivationNumerator G (bivariateMonomial2 (bidegreeIndex (N - 1) (a * N) idx3)))
    (fun idx4 => -(G * bivariateMonomial2 (bidegreeIndex (2 * N) (2 * a * N) idx4))) c) (bidegreeIndex (3 * N) (3 * a * N) o)

def syzygyMatrix (a N : ℕ) (G : R[X][X]) :
    Matrix (Fin ((2 * N + 1) * (2 * a * N + 1))) (Fin (syzygyColumnCount a N)) R := fun o c =>
  bivariateCoeff2 (Fin.addCases (motive := fun _ => R[X][X]) (fun idx => bivariateMonomial2 (bidegreeIndex (N - 1) (a * N) idx) * G)
    (fun idx2 => bivariateMonomial2 (bidegreeIndex (N - 1) (a * N) idx2) * derivative G) c) (bidegreeIndex (2 * N) (2 * a * N) o)
end Ring

def DifferentialRelation {K : Type} [Field K] (G u w : K[X][X]) : Prop :=
  derivative G * wronskianBracket G u - u * wronskianBracket G (derivative G) = G * w

def specializedMatrixRankCriteria : Prop :=
  ∀ (a N : ℕ) (R : Type) [CommRing R] (G : R[X][X]) (K : Type) [Field K] (φ : R →+* K), 1 ≤ N →
    bidegreeAtMost N (a * N) (G.map (mapRingHom φ)) →
    ((∀ u w : K[X][X], bidegreeAtMost (N - 1) (a * N) u → bidegreeAtMost (2 * N) (2 * a * N) w → DifferentialRelation (G.map (mapRingHom φ)) u w →
        w = 0 ∧ ∃ c : K, u = C (C c) * derivative (G.map (mapRingHom φ))) →
      differentialColumnCount a N ≤ ((differentialMatrix a N G).map φ).rank + 1) ∧
    (derivative (G.map (mapRingHom φ)) ≠ 0 → ∀ u w : K[X][X], bidegreeAtMost (N - 1) (a * N) u → bidegreeAtMost (2 * N) (2 * a * N) w →
      DifferentialRelation (G.map (mapRingHom φ)) u w → (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative (G.map (mapRingHom φ))) →
      ((differentialMatrix a N G).map φ).rank + 2 ≤ differentialColumnCount a N) ∧
    ((∀ x y : K[X][X], bidegreeAtMost (N - 1) (a * N) x → bidegreeAtMost (N - 1) (a * N) y →
        x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → x = 0 ∧ y = 0) →
      syzygyColumnCount a N ≤ ((syzygyMatrix a N G).map φ).rank) ∧
    (∀ x y : K[X][X], bidegreeAtMost (N - 1) (a * N) x → bidegreeAtMost (N - 1) (a * N) y →
      x * G.map (mapRingHom φ) + y * derivative (G.map (mapRingHom φ)) = 0 → (x ≠ 0 ∨ y ≠ 0) →
      ((syzygyMatrix a N G).map φ).rank < syzygyColumnCount a N)

def absoluteIrreducibilityRigidity : Prop :=
  IrreducibleDerivativeDivisionStatement → ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
    Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
    (∀ u w : L[X][X], u.natDegree ≤ N - 1 → DifferentialRelation G u w → w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
    (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0)

def boundedFactorizationWitnesses : Prop :=
  FactorizationDegreeBound → ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
    G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p → LaurentPoly a (a * N : ℕ) G →
    derivative G ≠ 0 ∧
    ((∃ u w : K[X][X], bidegreeAtMost (N - 1) (a * N) u ∧ bidegreeAtMost (2 * N) (2 * a * N) w ∧ DifferentialRelation G u w ∧
        (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
      (∃ x y : K[X][X], bidegreeAtMost (N - 1) (a * N) x ∧ bidegreeAtMost (N - 1) (a * N) y ∧ x * G + y * derivative G = 0 ∧
        (x ≠ 0 ∨ y ≠ 0)))

def sexticBound (a N : ℕ) : ℕ := 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4

def matrixEntryHeightBounds : Prop :=
  ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (ParameterInputIndex : (MvPolynomial (Fin 2) (𝓞 F))[X]) (Λ : ℝ), 0 ≤ Λ →
    HomogeneousMonicForm a N ParameterInputIndex → (∀ i m, Real.log (max 1 (house (((ParameterInputIndex.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    (∀ i j, Real.log (max 1 (house ((differentialMatrix a N (dehomogenizeCoefficients ParameterInputIndex) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (sexticBound a N)) ∧
    (∀ i j, Real.log (max 1 (house ((syzygyMatrix a N (dehomogenizeCoefficients ParameterInputIndex) i j : 𝓞 F) : F))) ≤ 2 * Λ + Real.log (sexticBound a N))

end ArithmeticCore.D
