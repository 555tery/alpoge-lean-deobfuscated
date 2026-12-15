/- Reading edition
Defines cell decompositions from a compatible bounded filtration pair, builds a
dimension-preserving closure operator respecting maps and block sums, and constructs such
decompositions from rescaled shifted filtrations.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.G.GradedSplittingOfFiltrations
import P.Auxiliary.C.ClippedFloorFiltrationComposition

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure CellDecomposition (M : FiniteRankModel.{0} K) where
  z : M.F
  z' : M.F
  R : ℕ
  of_equiv2 : Filtration2.IsOpposite z z'
  int : IsIntegerStep z R
namespace CellDecomposition
variable (c : CellDecomposition M)
theorem boundedBy_dual : IsIntegerStep c.z' c.R := OppositeSplitting.boundedBy_opposite c.of_equiv2 c.int
theorem smul_box_eq_zero (n : ℕ) : Filtration2.IsOpposite ((n : ℝ≥0) • c.z) ((n : ℝ≥0) • c.z') := c.of_equiv2.smul n
def smul (n : ℕ) : CellDecomposition M := ⟨(n : ℝ≥0) • c.z, (n : ℝ≥0) • c.z', n * c.R, c.smul_box_eq_zero n, c.int.smul n⟩
def cellClosure (ι : Type) [Fintype ι] (S : M.Sub ι) : M.Sub ι :=
  ⨆ m : ℤ, ((S ⊓ productSub fun _ => c.z.step m) ⊔ productSub fun _ => c.z.step (m + 1)) ⊓ productSub fun _ => c.z'.step (-m)
private theorem cellProjector_spec : OppositeSplitting.SplitData c.z c.z' c.R
    (OppositeSplitting.exists_stepProjectors c.of_equiv2 c.int).choose :=
  (OppositeSplitting.exists_stepProjectors c.of_equiv2 c.int).choose_spec
theorem cellClosure_mono (ι : Type) [Fintype ι] : Monotone (c.cellClosure ι) := OppositeSplitting.split_monotone
theorem dim_cellClosure (ι : Type) [Fintype ι] (S : M.Sub ι) : FiniteRankModel.size2 (c.cellClosure ι S) =
    FiniteRankModel.size2 S := c.cellProjector_spec.rank_split_eq S
theorem cellClosure_top (ι : Type) [Fintype ι] : c.cellClosure ι ⊤ = ⊤ := c.cellProjector_spec.split_top
theorem cellClosure_bot (ι : Type) [Fintype ι] : c.cellClosure ι ⊥ = ⊥ := c.cellProjector_spec.split_bot
theorem map_cellClosure_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι) :
    (c.cellClosure ι A).map t ≤ c.cellClosure κ (A.map t) := c.cellProjector_spec.map_split_le t A
theorem cellClosure_comap_le {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    c.cellClosure ι (B.comap2 t) ≤ (c.cellClosure κ B).comap2 t := c.cellProjector_spec.split_comap_le t B
theorem cellClosure_blockSum {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ) :
    c.cellClosure (ι ⊕ κ) (A.blockSum B) = (c.cellClosure ι A).blockSum (c.cellClosure κ B) := c.cellProjector_spec.split_sum A B
def pushforward2 : FiniteRankModel.DimensionPreservingMap M M where
  inducedMap ι _ := ⟨c.cellClosure ι, c.cellClosure_mono ι⟩
  rank_split_eq ι _ := c.dim_cellClosure ι
  split_top ι _ := c.cellClosure_top ι
  map_le := c.map_cellClosure_le
  le_comap := c.cellClosure_comap_le
  split_sum := c.cellClosure_blockSum
theorem isCellSplit_cellClosure (S : M.Sub Unit) : Filtration2.IsCellSplit c.z c.z' (c.cellClosure Unit S) :=
    c.cellProjector_spec.split_compatible S
theorem cellClosure_of_isCellSplit {S : M.Sub Unit} (h : Filtration2.IsCellSplit c.z c.z' S) : c.cellClosure Unit S = S :=
    c.cellProjector_spec.split_eq_self_of_compatible h
theorem inner_toFiltration_cell (x : M.F) : pairing2 (c.pushforward2.toFiltration3 x) c.z = pairing2 x c.z := by
  have law : Filtration2.jointMeasure (c.pushforward2.toFiltration3 x) c.z = Filtration2.jointMeasure x c.z :=
      Filtration2.jointMeasure_unique _ _ fun a b =>
    (Filtration2.jointMeasure_Ici_prod_Ici x c.z a b).trans (c.cellProjector_spec.rank_split_inf_real_step (x.step a) b).symm
  rw [Filtration2.inner_eq_integral_mul, Filtration2.inner_eq_integral_mul, law]
end CellDecomposition

theorem CellDecomposition.exists_idempotent_of_opposite (c : CellDecomposition M) : ∃ π : ℤ →
    M.toSubmoduleModel.endomorphismAlgebra, (∀ m, π m * π m = π m) ∧
    (∀ m m', m ≠ m' → π m * π m' = 0) ∧ ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, π m = 1 ∧
    (∀ m, SubmoduleModel.Sub.mapEnd (π m) ⊤ = c.z.step m ⊓ c.z'.step (-m)) ∧
    (∀ m : ℤ, c.z.step m = ⨆ i ≥ m, SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧ (∀ m : ℤ, c.z'.step (-m) = ⨆ i ≤ m,
        SubmoduleModel.Sub.mapEnd (π i) ⊤) ∧
    ∀ S : M.Sub Unit, Filtration2.IsCellSplit c.z c.z' S ↔ ∀ m, S.mapEnd (π m) ≤ S :=
  have h := c.cellProjector_spec
  ⟨OppositeSplitting.leadingCoefficientSpace _, h.gradedProjector_idempotent, fun _ _ => h.gradedProjector_mul_eq_zero,
      h.sum_gradedProjector_eq_one, h.range_gradedProjector, h.step_eq_iSup_graded_ge, h.opposite_step_eq_iSup_graded_le,
    h.isCellSplit_iff⟩
theorem exists_cellDecomposition_spec {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      (∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S) ∧
      ∀ m : ℤ, -(R : ℤ) < m → m ≤ R → c.z'.step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  have pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ.bot_lt
  have eq := OppositeSplitting.comp_clippedFloor_eq_normalizeTrunc (θ := θ) (R := R) pos n
  exact ⟨⟨_, _, R, h.comp _ (OppositeSplitting.clippedFloor_admissible pos)
      (OppositeSplitting.reflectedClippedFloor_admissible pos), eq ▸ boundedBy_rounded_truncation R _⟩, rfl, eq,
    fun _ => h.compatible_element_comp _ (OppositeSplitting.clippedFloor_admissible pos)
        (OppositeSplitting.reflectedClippedFloor_admissible pos), fun _ =>
        OppositeSplitting.comp_reflectedClippedFloor_step pos n'⟩
theorem exists_cellDecomposition {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ≥0} (hδ : δ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c : CellDecomposition M, c.R = R ∧ c.z = normalizeTrunc R ((δ⁻¹ • n).translate2 θ) ∧
      ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S :=
  (exists_cellDecomposition_spec h hδ θ R).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
end LocalModels
namespace PrimeCoordinates
export LocalModels (CellDecomposition)
end PrimeCoordinates
end AuxiliaryTheory
