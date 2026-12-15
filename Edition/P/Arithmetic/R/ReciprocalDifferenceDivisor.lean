/- Reading edition
Defines a homogeneous product encoding nonzero distinct parameters and avoidance of marked
points, constructs its associated pair and formulates a height inequality outside an
exceptional locus.
-/

module
public import P.Arithmetic.S.SuperellipticPointCountingFramework
public import P.Arithmetic.G.GenericPointCoordinateExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights

open NumberField Height IsDedekindDomain Real Module MvPolynomial StatementData ArithmeticCore.AmpleCotangent2.ForGenericSequence

def rootIndex {k n : ℕ} (j : Fin (k + 1)) : Fin (k + n + 1) := ⟨j, by omega⟩

def pointIndex {k n : ℕ} (i : Fin n) : Fin (k + n + 1) := ⟨k + 1 + i, by omega⟩

def appendRootsAndPoints {A : Type} {k n : ℕ} (ρ : Fin (k + 1) → A) (x : Fin n → A) : Fin (k + n + 1) → A := fun i =>
  if h : (i : ℕ) < k + 1 then ρ ⟨i, h⟩ else x ⟨i - (k + 1), by have := i.isLt; omega⟩

def markedPointVariable {k n : ℕ} (a : Fin (k + 2)) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  Fin.cases 0 (fun j => X (rootIndex j)) a

def increasingPairs2 (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.filter fun p => p.1 < p.2

def differenceProduct (k n : ℕ) : MvPolynomial (Fin (k + n + 1)) ℤ :=
  (∏ j : Fin (k + 1), X (rootIndex j)) * (∏ p ∈ increasingPairs2 k, (X (rootIndex p.1) - X (rootIndex p.2))) *
    ∏ i : Fin n, ∏ a : Fin (k + 2), (X (pointIndex i) - markedPointVariable a)

def differenceProductDegree (k n : ℕ) : ℕ := (k + 1) + (increasingPairs2 k).card + n * (k + 2)

theorem difference_product_homogeneous (k n : ℕ) : (differenceProduct k n).IsHomogeneous (differenceProductDegree k n) := by
  have hLin2 : ∀ (i : Fin n) (a : Fin (k + 2)),
      (X (pointIndex i) - markedPointVariable a : MvPolynomial (Fin (k + n + 1)) ℤ).IsHomogeneous 1 := by
    intro i a
    refine (isHomogeneous_X _ _).sub ?_
    cases a using Fin.cases with
    | zero => exact isHomogeneous_zero _ _ _
    | succ j => exact isHomogeneous_X _ _
  have h1 := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 1))) (fun j => X (rootIndex j)) (fun _ => 1)
    (fun j _ => isHomogeneous_X (R := ℤ) (rootIndex (n := n) j))
  have h2 := IsHomogeneous.prod (increasingPairs2 k) (fun p => (X (rootIndex p.1) - X (rootIndex p.2) :
    MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => 1) (fun p _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have h3 := IsHomogeneous.prod (Finset.univ : Finset (Fin n)) (fun i => ∏ a : Fin (k + 2),
    (X (pointIndex i) - markedPointVariable a : MvPolynomial (Fin (k + n + 1)) ℤ)) (fun _ => k + 2)
    (fun i _ => by
      simpa using IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) _ (fun _ => 1) (fun a _ => hLin2 i a))
  have := (h1.mul h2).mul h3
  simpa [differenceProduct, differenceProductDegree, mul_comm] using this

def differenceProductPair {k n : ℕ} (Q : NormalizedFieldGenerators (k + n)) {d : ℕ} (shiftDerivation : Basis (Fin d) Q.K (Derivation ℚ Q.K Q.K))
    (hg : aeval Q.x (differenceProduct k n) ≠ 0) : Pair where
  K := Q.K
  M := k + n
  x := Q.x
  x_zero := Q.x_zero
  x_ne := Q.x_ne
  auxProof := Q.auxProof
  n := d
  shiftDerivation := shiftDerivation
  r := 1
  g := fun _ => differenceProduct k n
  deg := fun _ => differenceProductDegree k n
  homogeneous := fun _ => difference_product_homogeneous k n
  proper := ⟨0, hg⟩

def genericReciprocalHeightBound : Prop :=
  ∀ (k n e : ℕ) (ε : ℝ), 0 < ε → ∀ P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ), P₀.IsPrime → X 0 - 1 ∈ P₀ →
    (∀ j, X j ∉ P₀) → (∀ j l, j ≠ l → X j - X l ∉ P₀) →
    ∃ (q : MvPolynomial (Fin (k + n + 1)) ℚ) (C : ℝ), q ∉ Ideal.map (rename (rootIndex (n := n))) P₀ ∧
      ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L,
        (∀ G ∈ P₀, aeval ρ G = 0) → ∀ x : Fin n → L, aeval (appendRootsAndPoints ρ x) q ≠ 0 →
          ∑ i, reciprocalDifferenceHeight ρ (x i) ≤ placeLogNormSum (badRootPlaces ρ ∪ ⋃ i, pointDifferencePlaces ρ (x i)) +
            ε * logHeight (appendRootsAndPoints ρ x) + log |(discr L : ℝ)| + e * C

end ArithmeticCore.ReciprocalDifferenceHeights
