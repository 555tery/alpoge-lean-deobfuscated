/- Reading edition
Collects basic facts about step fibers, including compatibility giving cancellation at
slot zero, monotonicity in the tolerance, norm bounds for H0 and the shifted vertex, and
nonpositive defects.
-/

module

public import P.PrimeCoordinates.S.StepFiberNormIdentities
public import P.PrimeCoordinates.A.ApproximateStepFibersFromGradedJets
import P.PrimeCoordinates.P.ProjectiveLineActionsAndGramIdentities
import P.PrimeCoordinates.P.PrimeFieldProjectiveFiltrationsAndJets
import P.PrimeCoordinates.S.ShiftedActionAndTransitivityLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DefectReduction
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
open EquivariantFiltrationPair VectorJetEstimates ResidualDecomposition

section PointedCurveExistence
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : EquivariantFiltrationPair a}
theorem first_two_slots_structure (X : EquivariantFiltrationPair a) : CompatibleOppositePairs2 (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.of_equiv2, isOpposite_f_h X 1, compatible_zero_f X 1, compatible_zero_h X 1⟩
theorem cancels_zero_of_compatible (h : Compatible3 G X) (i : ℕ) : X.cancelsAt 0 (G.f i) ∧ X.cancelsAt 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.cancelsOnSteps_F (admissible_coordForm 0) (by simp) (e_ne_zero2 i) (.inl (by simp [hi.symm])), h.cancelsAt_h_of_ne X hi⟩
theorem cancels_zero_V_pair_of_compatible (h : Compatible3 G X) : X.cancelsAt 0 G.V ∧ X.cancelsAt 0 G.V' :=
  ⟨X.of_equiv2.compatible_box h.1 h.2.2.1, X.of_equiv2.compatible_box h.2.1 h.2.2.2⟩
theorem defect_one_le_zero_add_V (G : EquivariantFiltrationPair a) (y : M.F) :
    sectionMassDefect (G.f 1) (G.h 1) y ≤ sectionMassDefect (G.f 0) (G.h 0) y + sectionMassDefect G.V G.V' y := by
  rw [f_one_eq_h_zero_box_vector_sum, h_one_eq_f_zero_box_dual_sum, sectionMassDefect, sectionMassDefect, sectionMassDefect]
  linarith [inner_box_left_of_compatible y (G.h 0) G.V, inner_box_left_of_compatible y (G.f 0) G.V']
theorem affine_compatible_map_V {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.AffineCompatible X X') :
    d.toFiltration3 X.V = X'.V ∧ d.toFiltration3 X.V' = X'.V' := by
  have f (i) : d.toDimensionPreservingMap.toFiltration3 (X.f i) = X'.f i := (h.F (e_ne_zero2 i)).symm
  have g (i) : d.toDimensionPreservingMap.toFiltration3 (X.h i) = X'.h i := (h.H (admissible_coordForm i)).symm
  constructor
  · rw [V, V, EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le _ (by rw [f, f, X.inner_zero_left3,
      X'.inner_zero_left3]), f, f]
  · rw [V', V', EquivariantDimensionMap.toFiltration3, toFiltration_box_of_gram_le _ (by rw [g, g,
      X.inner_zero_right3, X'.inner_zero_right3]), g, g]
end PointedCurveExistence

theorem cancels_on_steps_genericFiber (X : EquivariantFiltrationPair a) (t : OnePoint K) :
    Filtration2.CancelsOnSteps X.V X.V' ((primeFieldInterp X.coordinateSetoid).eval2 t) := by
  rw [projective_sum_eq_support_limit, generic_fiber_projective_limit]
  exact support_fiber_cancels_on_steps p _ _ t X.opposite_V (forall_mem_prime_projective_image fun s => by
    rw [extend_apply_projective_embedding]; exact (X.compatible_refl.cancels_plane_projective_values s).1)

variable {X G : EquivariantFiltrationPair a} {ε : ℝ} {Φ : EquivariantFamilyData X ε}
theorem slot_mono {η η' : ℝ} {Z : M.F} (h : Φ.SlotIndex η Z) (le : η ≤ η') : Φ.SlotIndex η' Z := fun arg =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (normOf_nonneg Z)) _).trans (h arg)
theorem step_bound_mono {η η' : ℝ} (h : Φ.BoundedTensorSublattice η) (le : η ≤ η') : Φ.BoundedTensorSublattice η' :=
    fun N φ hφ n n' hn hk =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (normOf_nonneg n)) _).trans (h N φ hφ n n' hn hk)
theorem norm_H0_le_star_add (Φ : EquivariantFamilyData X ε) : norm2 Φ.H₀ ≤ norm2 X.vectorStarAtInfinity +
    ε := by linarith [(abs_le.1 Φ.norm).2]
theorem norm_b_le_norm_H0 (Φ : EquivariantFamilyData X ε) : norm2 Φ.b ≤ norm2 Φ.H₀ := Φ.pairwise_H_basis.norm_limit_le2
theorem norm_shifted_le (Φ : EquivariantFamilyData X ε) : norm2 Φ.shiftedVertexProduct ≤ norm2 X.vectorStarAtInfinity +
    ε + (p + 1) / 2 * norm2 (X.f 0) := by
  have h := dist_box_eq_of_compatible Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [box_zero, ← norm2, ← norm2, ← norm2, normOf_smul, X.of_equiv2.norm_eq2] at h
  push_cast at h
  rw [EquivariantFamilyData.shiftedVertexProduct]
  linarith [norm_b_le_norm_H0 Φ, norm_H0_le_star_add Φ]

section Pos
variable (hΦ : ∀ Z, Φ.SlotIndex 0 Z)
include hΦ
theorem defect_nonpos_of_opposite_star {n n' : M.F} (hn : Filtration2.IsOpposite n n') (h : X.cancelsAt 0 n ∧ X.cancelsAt 0 n')
    (star : ∀ s, Filtration2.CancelsOnSteps n n' (X.F (projectiveVector s))) : sectionMassDefect n n' Φ.H₀ ≤ 0 := by
  have sum : ∑ s, pairing2 (X.F (projectiveVector s)) n + ∑ s, pairing2 (X.F (projectiveVector s)) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun s _ => (hn.compatible_iff_inner_add_eq_zero _).1 (star s)
  rw [sectionMassDefect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem vectorJet_defect_two_nonpos (hc : Compatible3 X G) : sectionMassDefect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  defect_nonpos_of_opposite_star hΦ (isOpposite_f_h G 2) (cancels_zero_of_compatible hc.symm 2) fun s =>
    hc.cancelsOnSteps_F (admissible_coordForm 2) (by simp) (projectiveVector_ne_zero s) (.inl (by cases s <;> simp [projectiveVector]))
theorem defect_V_nonpos_of_compatible (hc : Compatible3 X G) : sectionMassDefect G.V G.V' Φ.H₀ ≤ 0 :=
  defect_nonpos_of_opposite_star hΦ G.opposite_V (cancels_zero_V_pair_of_compatible hc.symm) fun s =>
      (hc.cancels_plane_projective_values s).2.1
end Pos

theorem cancels_zero_swapped_shifted {Ψ : EquivariantFamilyData X.dualValuation ε} (hΨ : ∀ Z, Ψ.SlotIndex 0 Z) (hc : Compatible3 X G) :
    G.cancelsAt 0 (a.toFiltration3 (swapCoords p 0 1) Ψ.shiftedVertexProduct) := by
  have h := cancelsOnSteps_action a (swapCoords p 0 1) (Ψ.levels_succ_of_defect_nonpos hc.dualValuation
      (vectorJet_defect_two_nonpos hΨ hc.dualValuation) 0).2
  rw [dual_f, dual_h, swap_action_f, swap_action_h, zero_add, Equiv.swap_apply_right] at h
  exact h.symm

end AuxiliaryTheory.PrimeCoordinates.DefectReduction
