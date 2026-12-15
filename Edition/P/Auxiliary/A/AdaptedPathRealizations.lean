/- Reading edition
Introduces admissible adapted partition paths, their quantile norms, coordinate and
product extension structures for relations, cut subspaces along scaled paths, step
realizations, and evaluation of schemes under a relation.
-/

module

public import P.Auxiliary.G.GaussianCutSubmodules
public import P.Auxiliary.G.GaussianFiltrationModelAxioms

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

def shift3 (x : PartitionPath BinaryIndex) (y : ℝ) : PartitionPath BinaryIndex :=
    if y ≤ 0 then PartitionPath.topPath else x.scale_transfer_props y

def IsAdmissible (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Prop := x.ImportedChain ∧ x.Adapted2 I

def quantileNorm (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : ℝ := √(PartitionPath.quantileInner I x x)

structure PartitionFiltrationModel (r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop where
  symmetry2 : r.IsEigen
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Config BinaryIndex)), (∀ k, (b k).c.ImportedChain) → (∀ i,
        (a i).c.ImportedChain) → IsLocalRenaming g →
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset BinaryIndex) (x : Bool → PartitionPath BinaryIndex), (∀ j, (x j).ImportedChain) →
      PartitionPath.Comparable3 I (x false) (x true) →
    IsGaussianRealizable r (fun j => shift3 (x j)) (fun j => shift3 (x j)) fun j j' => PartitionPath.quantileInner I (x j) (x j')
  add : ∀ (I I' : Finset BinaryIndex) (x x' : PartitionPath BinaryIndex), IsAdmissible I x → IsAdmissible I' x' → Disjoint I I' →
    IsGaussianRealizable r (fun j => shift3 (![x, x', x.add x'] j)) (fun j => shift3 (![x, x', x.add x'] j))
      !![PartitionPath.quantileInner I x x, 0, PartitionPath.quantileInner I x x;
        0, PartitionPath.quantileInner I' x' x', PartitionPath.quantileInner I' x' x';
        PartitionPath.quantileInner I x x, PartitionPath.quantileInner I' x' x', PartitionPath.quantileInner I x x +
            PartitionPath.quantileInner I' x' x']

structure CoordinateExtension (r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex))
    (I : Finset BinaryIndex) : Type 1 where
  C : Type
  R : Type
  r : TaggedMatrixRank C R
  pc : PartitionPath BinaryIndex → C
  pr : PartitionPath BinaryIndex → R
  cellChoice : PartitionPath BinaryIndex → ℝ → C
  sτ : PartitionPath BinaryIndex → ℝ → R
  symmetry2 : r.IsEigen
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι → Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ), (∀ k, IsAdmissible I (b k).c) → (∀ i, IsAdmissible I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, IsAdmissible I x → 0 < quantileNorm I x →
    LowerCut r (pc PartitionPath.topPath) (fun y => pr (shift3 x y)) (quantileNorm I x) b (cellChoice x b)
  target : ∀ x b, IsAdmissible I x → 0 < quantileNorm I x →
    UpperCut r (pr PartitionPath.topPath) (fun y => pc (shift3 x y)) (quantileNorm I x) b (sτ x b)
  identity_columns_formula : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc PartitionPath.topPath ∨ ∃ x b, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ a i = cellChoice x b) →
    (r.N (fun _ : ρ => ⟨pr PartitionPath.topPath, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc PartitionPath.topPath, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr PartitionPath.topPath, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  coordinate_rows_rank_bound : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr PartitionPath.topPath ∨ ∃ x β, IsAdmissible I x ∧ 0 < quantileNorm I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr PartitionPath.topPath, 0⟩) (fun _ : ρ => ⟨pc PartitionPath.topPath, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc PartitionPath.topPath, 0⟩) v + Fintype.card ρ

structure ProductExtension (r₀ : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) (I I' :
    Finset BinaryIndex) : Type 1 where
  A : CoordinateExtension r₀ I
  B : CoordinateExtension r₀ I'
  r : TaggedMatrixRank (A.C × B.C) (A.R × B.R)
  symmetry2 : r.IsEigen
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex × PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k,
        IsAdmissible I (b k).c.1 ∧ IsAdmissible I' (b k).c.2) →
    (∀ i, IsAdmissible I (a i).c.1 ∧ IsAdmissible I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  product_column_le_left : ∀ x b u', IsAdmissible I x → 0 < quantileNorm I x → r.ColumnDominatedBy (A.cellChoice x b,
      u') (A.pc PartitionPath.topPath, u')
  product_column_le_right : ∀ x b u, IsAdmissible I' x → 0 < quantileNorm I' x → r.ColumnDominatedBy (u,
      B.cellChoice x b) (u, B.pc PartitionPath.topPath)
  product_row_le_left : ∀ x b τ', IsAdmissible I x → 0 < quantileNorm I x → r.RowDominatedBy (A.sτ x b,
      τ') (A.pr PartitionPath.topPath, τ')
  product_row_le_right : ∀ x b τ, IsAdmissible I' x → 0 < quantileNorm I' x → r.RowDominatedBy (τ, B.sτ x b) (τ,
      B.pr PartitionPath.topPath)

abbrev cutSubspace {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (ρ :
    RankRealization r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.cut2 ⟨PartitionPath.topPath, 0⟩ (shift3 x) c b

structure StepRealization {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (ρ : RankRealization r) where
  W : IntervalDimensionModel ρ.M (ρ.U ⟨PartitionPath.topPath, 0⟩ ⊔ ρ.K ⟨PartitionPath.topPath, 0⟩) (ρ.K ⟨PartitionPath.topPath, 0⟩)
  F : PartitionPath BinaryIndex → W.N.F
  step : ∀ x, x.ImportedChain → ∀ b, (F x).step b = W.read Unit (cutSubspace ρ x 0 b)

def schemeValue (r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) {ρ κ : Type}
    [Fintype ρ] [Fintype κ] (s : Scheme2 BinaryIndex ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨PartitionPath.topPath, 0⟩) (fun i => ⟨shift3 (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end AuxiliaryTheory.PlanarValuation
