/- Reading edition
Defines numerical parameters, coordinate depths, integer evaluation tuples, lattice
constraints and polynomial embeddings for a construction with additional Witt coordinates
indexed by stages.
-/

import P.Arithmetic.A.ArithmeticWittVanishingConditions
import P.Arithmetic.A.ArithmeticConstraintAndVanishingData
import P.CoordinateModels.S.SevenSlotWittConstraintDimensions
import P.CoordinateModels.V.ValuedLatticeExpressionError
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials

section

noncomputable section
namespace ArithBounds.PrimeDefectBounds
open scoped NNReal BigOperators
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section ErrorScales
def errorScale (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def degreeFactor (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def stageScale (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * degreeFactor k) *
    (errorScale k / (k : ℝ) ^ 2) ^ (s - j)

def baseMargin (k s : ℕ) : ℝ := stageScale k s 1 * errorScale k / (20 * (k : ℝ) ^ 2)

def stageMargin (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * baseMargin k s

def tailBudget (k s j : ℕ) : ℝ := baseMargin k s + degreeFactor k * ∑ i ∈ Finset.Ioc j s, stageScale k s i

def stageExponent2 (k s j : ℕ) (N : ℝ) : ℕ := ⌊stageScale k s j * N⌋₊

def rawWeightGain (k s j G : ℕ) : ℝ := G *
    (stageScale k s j - 2 * stageScale k s (j - 1) - 4 * baseMargin k s) - 4 * baseMargin k s

def weightGain (k s j G : ℕ) : ℝ := max 0 (rawWeightGain k s j G)

def stageWeightThreshold (k s j : ℕ) (γ' : ℝ) : ℝ := stageScale k s j * γ' + stageMargin k s j + baseMargin k s

def gridMultiplier (k s : ℕ) : ℕ := ⌈(k : ℝ) / baseMargin k s⌉₊

def gridBound (d n k s : ℕ) : ℕ := ArithmeticCore.ConstantTuple2.dimensionDepthBound d n (gridMultiplier k s)

def stageGrowthBound (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * errorScale k) + 2) ^ (j + 1) / (stageScale k s 1 * errorScale k)

end ErrorScales
def tupleGridBound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := gridBound (Fintype.card ι) n k s

abbrev PrimeDefects (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) instDecidableEq5 (ι κ φ : Type) (s : ℕ) :
    DecidableEq (PrimeDefects ι κ φ s) := Classical.decEq _

abbrev PointBounds2 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section PrimeDefectParameters
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def defectDepth : PrimeDefects ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def stageSlots (i : Fin s) : Finset (PrimeDefects ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def relationSlots : Finset (PrimeDefects ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def gridConstraint (i : Fin s) : LatticeExpression (ArithmeticCore.Constraint (PrimeDefects ι κ φ s)
    (PointBounds2 ι s (tupleGridBound ι n s k))) :=
  .joinExpressions (.atom (.t (.inr (.inr (i, fun _ => 0))) (stageSlots κ i) (2 * baseMargin k s)))
    ((Finset.univ : Finset (ι → Fin (tupleGridBound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (stageSlots κ i) (2 * baseMargin k s)))

def relationConstraint : LatticeExpression (ArithmeticCore.Constraint (PrimeDefects ι κ φ s) (PointBounds2 ι s
    (tupleGridBound ι n s k))) :=
    .atom (.t (.inl ()) (relationSlots κ) (baseMargin k s))

end PrimeDefectParameters
section PrimeDefectEstimates
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def evaluationTuple (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    PointBounds2 ι s (tupleGridBound ι n s k) → PrimeDefects ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def baseCoord (n : ℕ) (v : CoordIndex (fun _ : ι => n)) : CoordIndex (defectDepth ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def embedBase (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι =>
        n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p)
    (defectDepth ι κ φ n s) :=
  rename (baseCoord (κ := κ) (φ := φ) (s := s) n)

end PrimeDefectEstimates
end ArithBounds.PrimeDefectBounds
