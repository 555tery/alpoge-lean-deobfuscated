/- Reading edition
Defines angular sectors, unimodular sector pieces and the reductions from finite sector
decompositions, sparsity and polynomial sections to quadraticity of packing polynomials.
-/

import P.Arithmetic.S.SectorPackingReductionFramework

noncomputable section
namespace ArithmeticCore.Deduction2.SectorPacking2
open MvPolynomial ArithmeticCore.Deduction2.BinaryValues2 ArithmeticCore.Deduction2.sourceSectorPacking
open scoped Polynomial

def sourceSector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def sourceDegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t}
    (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree = 2

structure UnimodularSectorPiece where
  (a b c d : ℤ)
  α : ℝ
  det : a * d - b * c = 1 ∨ a * d - b * c = -1
  pos : 0 < α

def UnimodularSectorPiece.set (p : UnimodularSectorPiece) : Set (ℚ × ℚ) := {z | (p.a * z.1 + p.b * z.2,
    p.c * z.1 + p.d * z.2) ∈ slopeSector p.α}

def HasUnimodularSectorCover (S : Set (ℚ × ℚ)) : Prop := ∃ P : List UnimodularSectorPiece, P ≠ [] ∧ ∀ z, z ∈ S ↔ ∃ p ∈ P, z ∈ p.set

def PacksLatticeSet (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)) : Prop :=
  Set.BijOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S} (Set.range (Nat.cast : ℕ → ℚ))

def SourceSectorDecomposition : Prop := ∀ s t : ℝ, s < t → HasUnimodularSectorCover {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sourceSector s t}

def SectorUnionPackingSparsity : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), HasUnimodularSectorCover S →
    PacksLatticeSet f S → 3 ≤ f.totalDegree → HasPowerSavingCount f S

def SectorUnionSparsityReduction : Prop :=
  PowerSavingClosure → CoordinateChangeTransport → RationalSectorDichotomy → IrrationalSlopeDichotomy →
      LineFamilyNotInjective → DegenerateFormsSparse → SparseMissesNatural → SectorUnionPackingSparsity

def EventualSectorUnionSections : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), HasUnimodularSectorCover S →
    PacksLatticeSet f S → HasPowerSavingCount f S →
  ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧
    val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def SectorUnionSectionsFromCurveBound : Prop := CurveValueSqrtCount → EventualSectorUnionSections

def SectorUnionPackingDegree : Prop := ∀ (f : BinaryPolynomial2) (S : Set (ℚ × ℚ)), HasUnimodularSectorCover S →
    PacksLatticeSet f S → f.totalDegree = 2

def SectorUnionDegreeReduction : Prop := FiniteCurvesMissPoint → SectorUnionPackingSparsity →
    EventualSectorUnionSections → SectorUnionPackingDegree

def AngularSectorDegreeReduction : Prop := SourceSectorDecomposition → SectorUnionPackingDegree → sourceDegreeTwo

end ArithmeticCore.Deduction2.SectorPacking2
