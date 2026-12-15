/- Reading edition
Defines square grid tensor contractions, multiplicity constraints for three local tensors,
geometric embeddings, and a diagonal cost for distances bounded away from opposite corner
pairs.
-/

module

public import P.Auxiliary.H.HomogeneousEuclideanFlatFrameworkPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

abbrev CellSide := Fin 2 × Bool
abbrev ImportedHeightTransferSite (g : ℕ) := Fin 2 → Fin g
abbrev GridEdge (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev Compatibility (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def cellEdge (s : ImportedHeightTransferSite g) (l : CellSide) : GridEdge g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def boundaryEdge (e : Compatibility g) : GridEdge g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def oppositeSideDelta (Q : Type) [DecidableEq Q] (z : CellSide → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def line_estimates (g : ℕ) (Q : Type) [DecidableEq Q] (x : Compatibility g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def gridContraction2 [Fintype Q] [DecidableEq Q] (B : ImportedHeightTransferSite g → (CellSide → Q) → ℚ) (x : Compatibility g → Q) : ℚ :=
  ∑ e : GridEdge g → Q, if ∀ p, e (boundaryEdge p) = x p then ∏ s, B s fun l => e (cellEdge s l) else 0

def fixedMultiplicityTensor (L : Fin 3 → (CellSide → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : CellSide → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def combined_hypotheses (L : Fin 3 → (CellSide → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : CellSide → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev CountingAndHeightBounds (g k : ℕ) := ImportedHeightTransferSite g → Fin 3 → Fin (k + 1)

def glue2 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CountingAndHeightBounds g k) : (Compatibility g → Fin k → Q) → ℚ :=
  gridContraction2 fun s => fixedMultiplicityTensor L k fun c => τ s c

def admissibleMultiplicityFamilies (g k j A A' : ℕ) : Finset (Fin j → CountingAndHeightBounds g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure Split2 [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = oppositeSideDelta Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def cellCenter (s : ImportedHeightTransferSite g) : EuclideanPlane := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def edgeMidpoint (e : GridEdge g) : EuclideanPlane :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev ExtendedGridPoint (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def extendedGridEmbedding {m : ℕ} (p : ExtendedGridPoint m) : EuclideanPlane := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def gridCorner (m : ℕ) (a b : Bool) : ExtendedGridPoint m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : ImportedHeightTransferSite (2 * m)) (l : CellSide) : ExtendedGridPoint m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def boundaryTarget {m : ℕ} (e : Compatibility (2 * m)) : ExtendedGridPoint m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def leadingCoefficientSpace {a h : ℕ} (s : ImportedHeightTransferSite (a * h)) : ImportedHeightTransferSite a := fun i => (s i).divNat

def coarsenBoundary {a h : ℕ} (e : Compatibility (a * h)) : Compatibility a := (e.1, e.2.1, e.2.2.divNat)

def BoundedOffDiagonals {m : ℕ} (d : ExtendedGridPoint m → ExtendedGridPoint m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (gridCorner m a b, gridCorner m (!a) (!b))) → d p q ≤ dist (extendedGridEmbedding p) (extendedGridEmbedding q)

def diagonalCost {m : ℕ} (d : ExtendedGridPoint m → ExtendedGridPoint m → ℝ) : ℝ :=
  d (gridCorner m true true) (gridCorner m false false) + d (gridCorner m true false) (gridCorner m false true)

end TensorWordExpansion

end AuxiliaryTheory
