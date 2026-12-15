/- Reading edition
Uses coordinate swaps and cell splitting on a coordinate hyperplane to establish Gram
vanishing for indicators and nonnegativity against a shifted vertex.
-/

module

public import P.PrimeCoordinates.S.StepFiberNormIdentities
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
    {a₂ : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair ResidualDecomposition

theorem coord_two_reindexed_swap_eq_zero {n : ℕ} (hn : n ≠ 1) (s : OnePoint (ZMod p)) :
    coordForm2 p 2 ((reindexHom p succEmbedding (swapCoords p 0 n)).1 (projectiveVector s)) = 0 := by
  have h₀ : (reindexHom p succEmbedding (swapCoords p 0 n)).1 (e p 0) = e p 0 :=
      reindexHom_e_of_notMem_range succEmbedding _ zero_notMem_range_succEmbedding
  have h₁ : (reindexHom p succEmbedding (swapCoords p 0 n)).1 (e p 1) = e p (n + 1) := by
    have := reindexHom_embedVector succEmbedding (swapCoords p 0 n) (e p 0)
    simpa using this
  have h₂ : coordForm2 p 2 (e p (n + 1)) = 0 := by
    rw [coordForm_e, ite_eq_right (by omega)]
  induction s using OnePoint.rec with
  | infty => exact (congrArg _ h₁).trans h₂
  | coe s => simp [projectiveVector, h₀, h₁, h₂]

theorem exists_basis_in_coord_two_kernel {v : CoordSpace p} (hWitness : v ≠ 0) (h : coordForm2 p 2 v = 0) :
    ∃ j, coordForm2 p 2 (e p j) = 0 ∧ vectorToForm v (e p j) ≠ 0 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hWitness
  refine ⟨j, ?_, ?_⟩
  · rw [coordForm_e, ite_eq_right]
    rintro rfl
    exact hj h
  · rwa [vectorToForm_symm, vectorToForm_e]

theorem gram_indicator_zero_of_cell_split (X : EquivariantFiltrationPair a) {A : M.Sub Unit}
    (hA : ∀ v ψ, coordForm2 p 2 v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) A) {v : CoordSpace p}
    (hWitness : v ≠ 0) (h : coordForm2 p 2 v = 0) : pairing2 (Filtration2.indicator2 A) (X.F v) = 0 ∧
        pairing2 (Filtration2.indicator2 A) (X.H (vectorToForm v)) = 0 := by
  obtain ⟨ψ, hψ, h₁⟩ := exists_homogeneous_chart_numerator hWitness
  obtain ⟨j, hj, h₂⟩ := exists_basis_in_coord_two_kernel hWitness h
  exact ⟨(X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm 2)) hA h hψ (h₁ ▸ one_ne_zero)).1,
    (X.gram_indicator_zero_of_cellSplit (.inr (admissible_coordForm 2)) hA hj (admissible_vectorToForm hWitness) h₂).2⟩

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a₂} (Φ :
    EquivariantFamilyData X 0)
variable {i : EquivariantEmbedding a a₂} (hΦ : Φ.Good i) {z : M.F} (h₀ : pairing2 (i.toFiltration3 z) (X.h 0) = 0)
  (hz : ∀ v ≠ 0, coordForm2 p 2 v = 0 → pairing2 (i.toFiltration3 z) (X.F v) = 0)
include hΦ h₀ hz
theorem gram_basis_dual_nonneg_of_ne_one {n : ℕ} (hn : n ≠ 1) : 0 ≤ pairing2 (i.toFiltration3 z) (Φ.H (e p n)) := by
  set g := reindexHom p succEmbedding (swapCoords p 0 n) with hg
  have back : a₂.toFiltration3 g (i.toFiltration3 (a.toFiltration3 g⁻¹ z)) = i.toFiltration3 z := by
    rw [← i.toFiltration_equivariant, ← GroupAction2.act_mul, mul_inv_cancel, GroupAction2.act_one]
  have move : ∀ x, pairing2 x (i.toFiltration3 (a.toFiltration3 g⁻¹ z)) = pairing2 (i.toFiltration3 z)
      (a₂.toFiltration3 g x) := fun x => by
    rw [← gram_action2 a₂ g, back, inner_comm]
  have h := hΦ.1 (a.toFiltration3 g⁻¹ z) (((isOpposite_f_h X 0).compatible_iff_inner_add_eq_zero _).2 ?_)
  · rw [move, Φ.G_equivariant _ _ (e_ne_zero2 0), swapCoords_e, Equiv.swap_apply_left, Finset.sum_eq_zero] at h
    · simpa using h
    · intro s _
      rw [move, X.F_equivariant _ _ (projectiveVector_ne_zero s)]
      exact hz _ (by simpa using projectiveVector_ne_zero s) (coord_two_reindexed_swap_eq_zero hn s)
  · rw [inner_comm, move, inner_comm _ (X.h 0), move, action_reindexSucc_f_zero, action_reindexSucc_h_zero,
      h₀, hz _ (e_ne_zero2 0) (by simp), add_zero]
theorem gram_shifted_vertex_nonneg : 0 ≤ pairing2 (i.toFiltration3 z) Φ.shiftedVertexProduct := by
  have hb : 0 ≤ pairing2 Φ.b (i.toFiltration3 z) := Φ.pairwise_H_basis.le_inner_limit_of_eventually <| by
    filter_upwards [eventually_ne_atTop 1] with n hn
    exact (gram_basis_dual_nonneg_of_ne_one Φ hΦ h₀ hz hn).trans_eq (inner_comm _ _)
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  rwa [inner_smul_right2, h₀, mul_zero, add_zero, inner_comm]

end AuxiliaryTheory.PrimeCoordinates.WeightedExtensions
