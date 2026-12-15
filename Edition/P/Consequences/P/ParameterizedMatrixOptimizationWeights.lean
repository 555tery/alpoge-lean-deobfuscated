/- Reading edition
Defines weighted rational sums of matrices selected by determinant and residue class,
allowing two arbitrary real weight functions and an adjustable contribution at zero.
-/

module
public import P.Consequences.D.DualMatrixFormVanishingPairings

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

def diagonalWithDet (t : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![t, 0; 0, 1]

def optDegree (i : ℕ) : ℕ := i / 3 + 1

def SlotMatrixCondition (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  X.det = (optDegree i : ZMod p) ∧
    (i % 3 = 0 ∧ X ≠ 0 ∧ traceAdjugatePairing X ψ = 0 ∨ i % 3 = 1 ∧ X ≠ 0 ∧ (∃ k : ZMod p, X = k • ψ) ∨
      i % 3 = 2 ∧ X = 0)

open Classical in
noncomputable def optMatrixSum (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (i : ℕ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (SlotMatrixCondition ψ i), Finsupp.single (optDegree i, X) 1

noncomputable def combinedResidueWeight (liftO hMinpolyEval : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i % 3 = 1 then 0 else liftO (optDegree i)) + (if i % 3 = 0 then 0 else hMinpolyEval (optDegree i))

open Classical in
noncomputable def singularOrthogonalVector (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  ∑ X ∈ Finset.univ.filter (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.det = 0 ∧ traceAdjugatePairing X ψ = 0),
      Finsupp.single (0, X) 1 + q • Finsupp.single (0, 0) 1

noncomputable def truncatedWeightedVector (q : ℚ) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w' : ℕ →
    ℚ) : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ :=
  singularOrthogonalVector q ψ + ∑ i ∈ Finset.range n, w' i • optMatrixSum ψ i

end ArithmeticResults
