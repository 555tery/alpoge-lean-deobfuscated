/- Reading edition
Defines finite parameter tuples, size hypotheses, discretized weights and thresholds, then
recursively builds lattice expressions and the associated rule system.
-/

import P.ExplicitBounds.P.PrimeDefectConstraintConstruction

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open ArithmeticCore ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

class Size2 where
  sz : ℕ → ℕ
  hundred_le_lam : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  exists_bounded_coeffs_det_ne_zero : ℕ → ℕ → ℕ → ℕ
  hLe14 : ∀ d n M, exists_bounded_coeffs_det_ne_zero d n M ≤ dimensionDepthBound d n M

variable [Size2]

abbrev ParameterTuple (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Size2.sz k)) × (Fin s → Fin (k * k * Size2.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def tupleGridBound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n
    (PrimeDefectBounds.gridMultiplier k s)
def extendGridIndex {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (tupleGridBound ι n s k + 1))
    (m : ι) : Fin (PrimeDefectBounds.tupleGridBound ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Size2.hLe14 _ _ _))

section tupleRuleSystem
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure SizeConditions : Prop where
  le : s ≤ k
  pos : 0 < PrimeDefectBounds.baseMargin k s
  count : PrimeDefectBounds.stageGrowthBound k s s / Size2.sz k < (PrimeDefectBounds.baseMargin k s / 2) ^ Fintype.card (CoordIndex
      (PrimeDefectBounds.defectDepth ι κ φ n s))
  theta : 3 ≤ PrimeDefectBounds.baseMargin k s * Size2.sz k
  exists_bounded_coeffs_det_ne_zero : tupleGridBound ι n s k < Size2.sz k
  log : (k + 1 : ℝ) * Real.log ((PrimeDefectBounds.gridBound (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ PrimeDefectBounds.errorScale k / k * Size2.sz k
  cmFieldPropertiesProof : (k + 2) ^ s * ((1 + (tupleGridBound ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Size2.sz k

variable {ι κ φ s k}
def tupleWeight2 (x : ParameterTuple ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) /
    (Size2.sz k : ℝ≥0)
def primeDefectWeight (x : ParameterTuple ι φ s k) : PrimeDefectBounds.PrimeDefects ι κ φ s → ℝ≥0
  | .inl l => tupleWeight2 x l
  | .inr (.inr (.inr (.inl (_, l)))) => tupleWeight2 x l
  | _ => 1
def tupleGamma (x : ParameterTuple ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Size2.sz k : ℝ)

variable (κ)
open Classical in
def gridConstraint (i : Fin s) : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
    (PrimeDefectBounds.PointBounds2 ι s
    (PrimeDefectBounds.tupleGridBound ι n s k))) :=
  .joinExpressions (.atom (.t (.inr (.inr (i,
      fun _ => 0))) (PrimeDefectBounds.stageSlots κ i) (2 * PrimeDefectBounds.baseMargin k s)))
    ((Finset.univ : Finset (ι → Fin (tupleGridBound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, extendGridIndex g))) (PrimeDefectBounds.stageSlots κ i) (2 * PrimeDefectBounds.baseMargin
          k s)))

open Classical in
def stageWeight2 (x : ParameterTuple ι φ s k) (i : Fin s) : PrimeDefectBounds.PrimeDefects ι κ φ s → ℝ≥0 := fun l =>
    if l ∈ PrimeDefectBounds.stageSlots κ i then primeDefectWeight x l else 0

open Classical in
def stageRule (x : ParameterTuple ι φ s k) (i : Fin s) (Pre : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
    (PrimeDefectBounds.PointBounds2 ι s
    (PrimeDefectBounds.tupleGridBound ι n s k)))) :
    Rule2 (PrimeDefectBounds.PrimeDefects ι κ φ s) (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)) where
  z := .inr (.inl i)
  T := PrimeDefectBounds.stageSlots κ i
  θ := PrimeDefectBounds.baseMargin k s
  ω := stageWeight2 κ x i
  γ := PrimeDefectBounds.stageWeightThreshold k s (i + 1) (tupleGamma x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := PrimeDefectBounds.weightGain k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ gridConstraint κ n i ⊓ PrimeDefectBounds.relationConstraint κ n }

def prefixExpression (x : ParameterTuple ι φ s k) : ℕ → LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
    (PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)))
  | 0 => PrimeDefectBounds.relationConstraint κ n
  | j + 1 => if h : j < s then prefixExpression x j ⊓ (stageRule κ n x ⟨j, h⟩ (prefixExpression x j)).K (.inl
      ()) else prefixExpression x j

def stageExpression (x : ParameterTuple ι φ s k) (i : Fin s) : LatticeExpression (Constraint (PrimeDefectBounds.PrimeDefects ι κ φ s)
    (PrimeDefectBounds.PointBounds2 ι s
    (PrimeDefectBounds.tupleGridBound ι n s k))) :=
  (stageRule κ n x i (prefixExpression κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def tupleRuleSystem (x : ParameterTuple ι φ s k) : RuleSystem where
  ι := PrimeDefectBounds.PrimeDefects ι κ φ s
  V := PrimeDefectBounds.PointBounds2 ι s (PrimeDefectBounds.tupleGridBound ι n s k)
  fin := inferInstance
  dec := PrimeDefectBounds.instDecidableEq5 ι κ φ s
  k := Size2.sz k
  n := n
  dep := PrimeDefectBounds.defectDepth ι κ φ n s
  τ := primeDefectWeight x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => stageRule κ n x i (prefixExpression κ n x i)
end tupleRuleSystem

end ArithBounds.DiscreteRules
