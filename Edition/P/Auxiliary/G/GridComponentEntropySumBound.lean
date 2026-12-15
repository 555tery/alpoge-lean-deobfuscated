/- Reading edition
Combines a Lipschitz bound on a planar map with an approximate isometry condition to bound
the summed component defects over all grid cells, through telescoping along rows.
-/

module

public import P.Auxiliary.P.PlanarGridEmbeddingDistances
public import P.Auxiliary.L.LogComplexityFunctionals

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorWordExpansion.GridDistortion

theorem sum_telescope_divNat {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have hDivNatEqA : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [hDivNatEqA, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : TensorValuation P) {g m h : ℕ} {κ : ℝ} (ι : ExtendedGridPoint m → P) (Φ : EuclideanPlane → P)

def IsLipschitzOnSquare : Prop :=
  ∀ a a' : EuclideanPlane, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def ControlledApprox (κ : ℝ) : Prop := ∀ a : EuclideanPlane, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) -
    dist a (extendedGridEmbedding p)| ≤ κ

noncomputable def componentEntropy (s : ImportedHeightTransferSite (2 * m * h)) (l : CellSide) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l)) - F.d (Φ (edgeMidpoint (cellEdge s l)))
        (ι (target (leadingCoefficientSpace s) l)))

variable {F Φ}

theorem IsLipschitzOnSquare.dist_cellCenter_edgeMidpoint_le (hΦ : IsLipschitzOnSquare F Φ) (s :
    ImportedHeightTransferSite g) (l : CellSide) :
    F.d (Φ (cellCenter s)) (Φ (edgeMidpoint (cellEdge s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (abs_cellCenter_coord_le s) (abs_edgePoint_coord_le _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [cellCenter_eq_pointToModel s i, edgeMidpoint_cellEdge_eq, l1_dist_pointToModel_first]
  cases b
  · simp only [Bool.false_eq_true, ite_false, mid_sub_gridNode, abs_of_nonneg hg]
  · simp only [ite_true, mid_sub_gridNode_succ, abs_neg, abs_of_nonneg hg]

theorem IsLipschitzOnSquare.componentEntropy_le_signed_diff (hΦ : IsLipschitzOnSquare F Φ) (s :
    ImportedHeightTransferSite (2 * m * h)) (i : Fin 2) (b : Bool) :
    componentEntropy F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (point2 i (gridNode2 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (leadingCoefficientSpace s) (i, b))) -
        F.d (Φ (point2 i (gridNode2 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target
            (leadingCoefficientSpace s) (i, b)))) := by
  have h₁ := F.d_triangle (Φ (edgeMidpoint (cellEdge s (i, !b)))) (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) (i, b)))
  have h₂ := hΦ.dist_cellCenter_edgeMidpoint_le s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.d_comm] at h₂
  rw [componentEntropy]
  rw [edgeMidpoint_cellEdge_eq] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem IsLipschitzOnSquare.row_sum_componentEntropy_le (hΦ : IsLipschitzOnSquare F Φ) (hι : ControlledApprox F ι Φ κ)
    (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, componentEntropy F ι Φ (axisPoint i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (point2 i (gridNode2 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (axisPoint i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := signed_dist_drop_ge hm i b a r
    have h₁ := abs_le.1 (hι _ (abs_pointToModel_le_two i (abs_gridNode_le_two (Nat.mul_le_mul_right h a.2.le)) (abs_mid_le_two r))
      (target (axisPoint i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (abs_pointToModel_le_two i (abs_gridNode_le_two (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (abs_mid_le_two r)) (target (axisPoint i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, componentEntropy F ι Φ (axisPoint i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [selectedShiftedBase_self, selectedShiftedBase_rev,
            coarsen_selectedShiftedBase] using hΦ.componentEntropy_le_signed_diff ι (axisPoint i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_telescope_divNat, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem IsLipschitzOnSquare.sum_componentEntropy_le (hΦ : IsLipschitzOnSquare F Φ) (hι : ControlledApprox F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : ImportedHeightTransferSite (2 * m * h), ∑ l, componentEntropy F ι Φ s l ≤ 4 * ((2 * m * h :
        ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_eq_sum_selectedShiftedBase l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.row_sum_componentEntropy_le hι hm l.1 l.2 r).trans_eq (by simp)

theorem ControlledApprox.abs_dist_cellCenter_target_sub_one_le (hι : ControlledApprox F ι Φ κ) (s :
    ImportedHeightTransferSite (2 * m * h)) (l : CellSide) :
    |F.d (Φ (cellCenter s)) (ι (target (leadingCoefficientSpace s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (abs_cellCenter_coord_le s) _) (abs_dist_cellCenter_target_sub_one_le2 s l))

theorem ControlledApprox.dist_boundary_target_le (hι : ControlledApprox F ι Φ κ) (e : Compatibility (2 * m * h)) :
    F.d (Φ (edgeMidpoint (boundaryEdge e))) (ι (boundaryTarget (coarsenBoundary e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (abs_edgePoint_coord_le (boundaryEdge e)) (boundaryTarget (coarsenBoundary e)))).2
  linarith [dist_boundaryEdge_coarsen_le e]

end AuxiliaryTheory.TensorWordExpansion.GridDistortion
