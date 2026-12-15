/- Reading edition
Defines cells obtained by rounding a scaled translated filtration, proves their existence,
cancellation and step properties, a distance bound to the original pair, gluing of cells
along pieces, and shifting of cells.
-/

module

public import P.PrimeCoordinates.G.GradedPieceDecompositionOfCells
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

structure IsRoundedCell (n n' : M.F) (κ : ℝ≥0) (θ : ℝ) (R : ℕ) (c : LocalModels.CellDecomposition M) : Prop where
  of_equiv2 : Filtration2.IsOpposite n n'
  range : c.R = R
  z : c.z = normalizeTrunc R ((κ • n).translate2 θ)
  cellSplit_transport : ∀ S, Filtration2.IsCellSplit n n' S → Filtration2.IsCellSplit c.z c.z' S

theorem exists_roundedCell {n n' : M.F} (h : Filtration2.IsOpposite n n') {κ : ℝ≥0} (hκ : κ ≠ 0) (θ : ℝ) (R : ℕ) :
    ∃ c, IsRoundedCell n n' κ θ R c := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_cellDecomposition h (inv_ne_zero hκ) θ R
  exact ⟨c, h, h₁, by rwa [inv_inv] at h₂, h₃⟩

theorem primePowerCell_spec (p : ℕ) [Fact p.Prime] {n n' : M.F} (h : Filtration2.IsOpposite n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ) :
    IsRoundedCell n n' ((p : ℝ≥0) ^ j) θ (ϱ * p ^ j) (primePowerCell p h j θ ϱ) := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_cellDecomposition h (inv_prime_pow_ne_zero p j) θ (ϱ * p ^ j)).choose_spec
  exact ⟨h, h₁, h₂.trans (by rw [inv_inv]), h₃⟩

theorem map_normalizeTrunc_smul_translate (f : M.Sub Unit →o N.Sub Unit) (hWitness ht) (R : ℕ) (κ : ℝ≥0) (θ : ℝ) (n : M.F) :
    Filtration2.map2 f hWitness ht (normalizeTrunc R ((κ • n).translate2 θ)) = normalizeTrunc R ((κ •
        Filtration2.map2 f hWitness ht n).translate2 θ) := by
  rw [← Filtration2.map_smul2]
  exact congrArg (Filtration2.discretize 1 0 one_pos) (Filtration2.map_truncate f hWitness ht R ((κ • n).translate2 θ))

namespace IsRoundedCell
variable {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : LocalModels.CellDecomposition M} (h : IsRoundedCell n n' κ θ R c)
include h
theorem eval_pairing_cancels {x} (hx : Filtration2.CancelsOnSteps n n' x) : Filtration2.CancelsOnSteps c.z c.z' x :=
    fun a => h.cellSplit_transport _ (hx a)

theorem admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps n n' c.z ∧ Filtration2.CancelsOnSteps n n' c.z' :=
  h.of_equiv2.compatible_pairs_swap c.of_equiv2 (h.eval_pairing_cancels h.of_equiv2.compatible_left)
      (h.eval_pairing_cancels h.of_equiv2.compatible_right)

theorem cancels_cell_of_cancels {u u'} (hu : Filtration2.IsOpposite u u') (h₁ : Filtration2.CancelsOnSteps u u' n)
    (h₂ : Filtration2.CancelsOnSteps u u' n') :
    Filtration2.CancelsOnSteps u u' c.z ∧ Filtration2.CancelsOnSteps u u' c.z' :=
  have := h.of_equiv2.compatible_pairs_swap hu h₁ h₂
  hu.compatible_pairs_swap c.of_equiv2 (h.eval_pairing_cancels this.1) (h.eval_pairing_cancels this.2)

theorem zPrime_eq_of_isOpposite {y} (hy : Filtration2.IsOpposite c.z y) (hk : Filtration2.CancelsOnSteps n n' y) : c.z' =
    y := (c.of_equiv2.eq_of_compatible_opposite hy (h.eval_pairing_cancels hk)).symm

theorem step_trichotomy (hκ : κ ≠ 0) (a : ℝ) : c.z.step a = ⊤ ∨ c.z.step a = ⊥ ∨ ∃ b, c.z.step a = n.step b := by
  rw [h.z, normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, Filtration2.smul_step_of_ne_zero hκ _ _⟩), .inr (.inl rfl)]

theorem dist_le2 (hM : M.mass2 = 1) (hκ : κ ≠ 0) (hθ : |θ| ≤ 1) {ϱ : ℝ≥0} (hR : (R : ℝ≥0) = κ * ϱ) :
    dist (κ⁻¹ • c.z) n ≤ dist n (n.truncate2 ϱ) + 2 / κ ∧ dist (κ⁻¹ • c.z') n' ≤ dist n (n.truncate2 ϱ) + 2 / κ := by
  have hM' : mass2 (M.Sub Unit) = 1 := hM
  have e : dist (κ⁻¹ • c.z') n' = dist (κ⁻¹ • c.z) n := by
    refine Filtration2.IsOpposite.dist_eq2 (smul_box_eq_zero c.of_equiv2 _) h.of_equiv2
        ((h.of_equiv2.compatible_iff_inner_add_eq_zero _).2 ?_) fun a => ?_
    · exact Orthogonal2.smul ((h.of_equiv2.compatible_iff_inner_add_eq_zero _).1 h.admissibleMultiplicityFamilies.2) _
    · exact (h.eval_pairing_cancels h.of_equiv2.compatible_left a).smul _
  rw [e, and_self]
  have h₁ : dist c.z (((κ • n).translate2 θ).truncate2 R) ≤ 1 := by
    simpa only [h.z, normalizeTrunc, hM', Real.sqrt_one, mul_one, dist_comm] using
      Filtration2.dist_discretize_le (θ := 0) one_pos (((κ • n).translate2 θ).truncate2 R)
  have h₂ : dist (((κ • n).translate2 θ).truncate2 R) ((κ • n).truncate2 R) ≤ 1 := by
    refine ((Filtration2.lipschitz_truncate _).dist_le_mul _ _).trans ?_
    rwa [Filtration2.dist_translate_self hM', NNReal.coe_one, one_mul]
  have h₃ : dist ((κ • n).truncate2 R) (κ • n) = κ * dist n (n.truncate2 ϱ) := by
    rw [hR, Filtration2.truncate_smul hκ, MetricCone.dist_smul_smul, dist_comm]
  have h₄ := dist_triangle4 c.z (((κ • n).translate2 θ).truncate2 R) ((κ • n).truncate2 R) (κ • n)
  have hκ' : (0 : ℝ) < κ := by positivity
  calc dist (κ⁻¹ • c.z) n = dist (κ⁻¹ • c.z) (κ⁻¹ • κ • n) := by rw [← mul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = dist c.z (κ • n) / κ := by rw [MetricCone.dist_smul_smul, NNReal.coe_inv, inv_mul_eq_div]
    _ ≤ (κ * dist n (n.truncate2 ϱ) + 2) / κ := by gcongr; linarith
    _ = _ := by field_simp
end IsRoundedCell

section Parameters
variable (e : LocalModels.CellDecomposition M) {x : ℤ → M.F} {R : ℕ}

private theorem exists_glued_step (hx : ∀ m, IsIntegerStep (x m) R) : ∃ y : M.F, IsIntegerStep y R ∧
    Filtration2.CancelsOnSteps e.z e.z' y ∧
    ∀ m t, y.step t ⊓ gradedPiece e m = (x m).step t ⊓ gradedPiece e m := by
  have int : ∀ a : ℝ, ((pieceRange e).sup fun m => (x m).step a ⊓ gradedPiece e m) =
      (pieceRange e).sup fun m => (x m).step (⌈a⌉ : ℤ) ⊓ gradedPiece e m := fun a => by simp only [← (hx _).1 a]
  have low : ((pieceRange e).sup fun m => (x m).step (-R) ⊓ gradedPiece e m) = ⊤ := by
    simp only [(hx _).2.1, top_inf_eq]
    exact sup_gradedPiece_eq_top e
  have high : ((pieceRange e).sup fun m => (x m).step (R + 1) ⊓ gradedPiece e m) = ⊥ := by simp [(hx _).2.2]
  have toFiltration3 : IsFiltration fun a : ℝ => (pieceRange e).sup fun m => (x m).step a ⊓ gradedPiece e m := by
    refine .of_abs_le (fun a b h => Finset.sup_mono_fun fun m _ => inf_le_inf_right _ ((x m).anti h))
      (fun a => ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩) ⟨-R, low⟩ ⟨R + 1, high⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    rw [int s, int a, this]
  refine ⟨toFiltration3.toFiltration3, ⟨int, low, high⟩, fun a => ?_, fun m t => ?_⟩
  · rw [IsFiltration.toFiltration_step]
    exact isCellSplit_finset_sup2 _ fun m => inf_le_right
  rw [IsFiltration.toFiltration_step, finset_sup_inf_piece _ fun m => inf_le_right]
  split_ifs with hm
  · rfl
  · rw [gradedPiece_eq_bot_of_not_mem hm, inf_bot_eq]

theorem exists_glued_cell (cs : ℤ → LocalModels.CellDecomposition M) (hR : ∀ m, (cs m).R ≤ R)
    (hk : ∀ m, Filtration2.CancelsOnSteps e.z e.z' (cs m).z ∧ Filtration2.CancelsOnSteps e.z e.z' (cs m).z') : ∃ c,
        GluedAlongPieces e c cs := by
  obtain ⟨y, int, hLim, hy⟩ := exists_glued_step e fun m => (cs m).int.mono (hR m)
  obtain ⟨y', -, ky', hy'⟩ := exists_glued_step e fun m => (cs m).boundedBy_dual.mono (hR m)
  refine ⟨⟨y, y', R, Filtration2.opposite_of_disjoint_steps (fun a b hab => ?_) ?_, int⟩, ⟨hLim, ky'⟩, fun m t => ⟨hy m t, hy' m t⟩⟩
  · refine eq_of_pieces_eq (e.of_equiv2.isCellSplit_sup_inf (hLim a) (ky' b)).2 (Filtration2.isCellSplit_bot _ _) fun m _ => ?_
    rw [inf_inf_distrib_right, hy, hy', ← inf_inf_distrib_right, (cs m).of_equiv2.step_inf hab]
  · have mean : ∀ {u : M.F}, Filtration2.CancelsOnSteps e.z e.z' u → u.mean2 = ∑ m ∈ pieceRange e,
      pairing2 (Filtration2.indicator2 (gradedPiece e m)) u := fun hu => by
      simpa [Filtration2.indicator_top, Filtration2.inner_const_left] using gram_indicator_eq_sum_pieces e.of_equiv2.isCellSplit_top hu
    rw [mean hLim, mean ky', ← Finset.sum_add_distrib]
    refine (Finset.sum_eq_zero fun m _ => ?_).ge
    have swap := (cs m).of_equiv2.compatible_pairs_swap e.of_equiv2 (hk m).1 (hk m).2
    rw [gram_indicator_congr (hy m), gram_indicator_congr (hy' m)]
    exact piece_isCellSplit_of_cancels (cs m).of_equiv2 swap.1 swap.2 m
end Parameters

def shiftCell (c : LocalModels.CellDecomposition M) (k : ℤ) : LocalModels.CellDecomposition M :=
  ⟨c.z.translate2 k, c.z'.translate2 (-k), c.R + k.natAbs, c.of_equiv2.translate2 k, c.int.translate2 k⟩

theorem shiftCell_cancels {c : LocalModels.CellDecomposition M} {n n' : M.F} (h : Filtration2.CancelsOnSteps n n' c.z ∧
    Filtration2.CancelsOnSteps n n' c.z') (k : ℤ) :
    Filtration2.CancelsOnSteps n n' (shiftCell c k).z ∧ Filtration2.CancelsOnSteps n n' (shiftCell c k).z' :=
  ⟨fun _ => h.1 _, fun _ => h.2 _⟩

end AuxiliaryTheory.PrimeCoordinates
