/- Reading edition
Defines planar model points, grid nodes and cell midpoints, then proves coordinate bounds,
exact and approximate Euclidean distance formulas, reindexing sums, and distance estimates
between grid edges and coarse boundary targets.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorWordExpansion.CellGrid

noncomputable def point2 (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_pointToModel_le_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) :
    |point2 i x y j| ≤ 2 := by
  simp only [point2, PiLp.toLp_apply]; split_ifs <;> assumption

theorem l1_dist_pointToModel_first (i : Fin 2) (x x' y : ℝ) :
    |point2 i x y 0 - point2 i x' y 0| + |point2 i x y 1 - point2 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [point2]

theorem dist_pointToModel_eq (i : Fin 2) (x y x' y' : ℝ) :
    dist (point2 i x y) (point2 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  fin_cases i <;> simp [point2, Real.dist_eq, sq_abs, add_comm]

theorem abs_sub_le_dist_pointToModel (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (point2 i x y) (point2 i x' y') := by
  rw [dist_pointToModel_eq]; exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_pointToModel_le_add (i : Fin 2) (x y x' y' : ℝ) :
    dist (point2 i x y) (point2 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [dist_pointToModel_eq, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), sq_abs (y - y'), abs_nonneg (x - x'), abs_nonneg (y - y'),
    mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_pointToModel_le_of_half_le (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (point2 i x y) (point2 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [dist_pointToModel_eq, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs (x - x'), mul_nonneg (sub_nonneg.2 hx) (sq_nonneg (y - y')),
    sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def gridNode2 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_gridNode_le_two {n : ℕ} (hn : n ≤ g) : |gridNode2 g n| ≤ 2 := by
  have : (n : ℝ) ≤ g := by exact_mod_cast hn
  have : 2 * (n : ℝ) / g ≤ 2 := div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [gridNode2, abs_le]; constructor <;> linarith [show 0 ≤ 2 * (n : ℝ) / g by positivity]

theorem abs_mid_le_two (n : Fin g) : |mid g n| ≤ 2 := by
  have : ((n : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast n.isLt
  have : (2 * ((n : ℕ) : ℝ) + 1) / g ≤ 2 :=
    div_le_of_le_mul₀ (by positivity) zero_le_two (by linarith)
  rw [mid, abs_le]; constructor <;> linarith [show 0 ≤ (2 * ((n : ℕ) : ℝ) + 1) / g by positivity]

theorem mid_sub_gridNode (g n : ℕ) : mid g n - gridNode2 g n = 1 / g := by
  simp only [mid, gridNode2]; ring

theorem mid_sub_gridNode_succ (g n : ℕ) : mid g n - gridNode2 g (n + 1) = -(1 / g) := by
  simp only [mid, gridNode2]; push_cast; ring

theorem gridNode_mul (hh : 0 < h) (a : ℕ) : gridNode2 (2 * m * h) (a * h) = a / m - 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [gridNode2]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  simp only [gridNode2]; push_cast; field_simp; ring

theorem mid_sub_coarse_mem_Icc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hpos := n.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hpos
  have hd : ((n : ℕ) : ℝ) = h * (n.divNat : ℕ) + ((n : ℕ) % h : ℕ) := by
    rw [Fin.coe_divNat]; exact_mod_cast (Nat.div_add_mod _ _).symm
  have hr : (((n : ℕ) % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt _ hh
  have hMCastPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hHCastPos : (0 : ℝ) < h := by exact_mod_cast hh
  have key : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) =
      (2 * (((n : ℕ) % h : ℕ) : ℝ) + 1) / (2 * m * h) := by
    rw [mid, hd]; push_cast; field_simp; ring
  rw [key, Set.mem_Icc]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hMCastPos]
  nlinarith [mul_le_mul_of_nonneg_left hr hMCastPos.le]

def axisPoint (i : Fin 2) (x r : Fin g) : ImportedHeightTransferSite g := fun j => if j = i then x else r

@[simp] theorem selectedShiftedBase_self (i : Fin 2) (x r : Fin g) : axisPoint i x r i = x := by
  simp [axisPoint]

@[simp] theorem selectedShiftedBase_rev (i : Fin 2) (x r : Fin g) : axisPoint i x r i.rev = r := by
  fin_cases i <;> rfl

theorem coarsen_selectedShiftedBase {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) :
    leadingCoefficientSpace (axisPoint i x r) = axisPoint i x.divNat r.divNat := by
  funext j; simp only [leadingCoefficientSpace, axisPoint]; split_ifs <;> rfl

theorem sum_eq_sum_selectedShiftedBase (i : Fin 2) (f : ImportedHeightTransferSite g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (axisPoint i x r) := by
  have hs : ∀ s : ImportedHeightTransferSite g, axisPoint i (s i) (s i.rev) = s := fun s => by
    funext j; fin_cases i <;> fin_cases j <;> rfl
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun s : ImportedHeightTransferSite g => (s i.rev, s i), fun p => axisPoint i p.2 p.1, hs,
    fun p => by simp⟩ _ _ fun s => congrArg f (hs s).symm

theorem cellCenter_eq_pointToModel (s : ImportedHeightTransferSite g) (i : Fin 2) :
    cellCenter s = point2 i (mid g (s i)) (mid g (s i.rev)) := by
  simp only [cellCenter, point2, mid]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> simp

theorem edgeMidpoint_eq_pointToModel (e : GridEdge g) : edgeMidpoint e = point2 e.1 (gridNode2 g e.2.1) (mid g e.2.2) := rfl

theorem edgeMidpoint_cellEdge_eq (s : ImportedHeightTransferSite g) (i : Fin 2) (b : Bool) :
    edgeMidpoint (cellEdge s (i, b)) = point2 i (gridNode2 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> simp [edgeMidpoint_eq_pointToModel, cellEdge]

theorem abs_cellCenter_coord_le (s : ImportedHeightTransferSite g) (j : Fin 2) : |cellCenter s j| ≤ 2 :=
  abs_mid_le_two (s j)

theorem abs_edgePoint_coord_le (e : GridEdge g) (j : Fin 2) : |edgeMidpoint e j| ≤ 2 := by
  rw [edgeMidpoint_eq_pointToModel]
  exact abs_pointToModel_le_two _ (abs_gridNode_le_two (Nat.lt_succ_iff.mp e.2.1.isLt)) (abs_mid_le_two _) j

theorem embed_target (α : ImportedHeightTransferSite (2 * m)) (i : Fin 2) (b : Bool) : extendedGridEmbedding (target α (i, b)) =
    point2 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (α 0).pos; omega)
  simp only [extendedGridEmbedding, point2, target]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem embedding_boundaryTarget_eq (e : Compatibility (2 * m)) :
    extendedGridEmbedding (boundaryTarget e) = point2 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  obtain ⟨i, b, r⟩ := e
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := r.pos; omega)
  simp only [extendedGridEmbedding, point2, boundaryTarget]
  congr 1; funext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp <;> field_simp <;> ring

theorem edgeMidpoint_boundaryEdge_eq (e : Compatibility g) :
    edgeMidpoint (boundaryEdge e) = point2 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  obtain ⟨i, b, r⟩ := e
  have hg : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  rw [edgeMidpoint_eq_pointToModel]
  cases b <;> simp [boundaryEdge, gridNode2, mul_div_assoc, hg] <;> norm_num

theorem dist_boundaryEdge_coarsen_le (e : Compatibility (2 * m * h)) :
    dist (edgeMidpoint (boundaryEdge e)) (extendedGridEmbedding (boundaryTarget (coarsenBoundary e))) ≤ 1 / m := by
  obtain ⟨i, b, r⟩ := e
  rw [edgeMidpoint_boundaryEdge_eq, embedding_boundaryTarget_eq]
  refine (dist_pointToModel_le_add _ _ _ _ _).trans ?_
  have := mid_sub_coarse_mem_Icc r
  have key : |mid (2 * m * h) r - (((r.divNat : ℕ) : ℝ) / m - 1)| ≤ 1 / m := by
    rw [abs_of_nonneg this.1]; exact this.2
  cases b <;> simpa [coarsenBoundary] using key

theorem abs_dist_cellCenter_target_sub_one_le2 (s : ImportedHeightTransferSite (2 * m * h)) (l : CellSide) :
    |dist (cellCenter s) (extendedGridEmbedding (target (leadingCoefficientSpace s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  obtain ⟨hu0, hu1⟩ := mid_sub_coarse_mem_Icc (s i)
  obtain ⟨hLowerLe3, hv1⟩ := mid_sub_coarse_mem_Icc (s i.rev)
  have hσ : (if b then 1 else -1 : ℝ) = 1 ∨ (if b then 1 else -1 : ℝ) = -1 := by cases b <;> simp
  rw [cellCenter_eq_pointToModel s i, embed_target, abs_le]
  simp only [leadingCoefficientSpace]
  generalize (if b then 1 else -1 : ℝ) = σ at *
  generalize mid (2 * m * h) (s i) = x at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = x' at *
  have : 2 / (m : ℝ) = 2 * (1 / m) := by ring
  refine ⟨le_trans ?_ (sub_le_sub_right (abs_sub_le_dist_pointToModel ..) 1),
    (sub_le_sub_right (dist_pointToModel_le_add ..) 1).trans ?_⟩ <;> try rw [abs_of_nonneg hLowerLe3]
  all_goals rcases abs_cases (x - (x' + σ)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rw [ha] <;>
    rcases hσ with rfl | rfl <;> linarith

theorem signed_dist_drop_ge (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m))
    (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (point2 i (gridNode2 (2 * m * h) (a * h)) (mid (2 * m * h) r))
          (extendedGridEmbedding (target (axisPoint i a r.divNat) (i, b))) -
        dist (point2 i (gridNode2 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (extendedGridEmbedding (target (axisPoint i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_ne_zero fun h0 => by have := r.pos; simp [h0] at this
  have hμ : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hμ0 : 0 ≤ 1 / (m : ℝ) := by positivity
  obtain ⟨hLowerLe3, hv1⟩ := mid_sub_coarse_mem_Icc r
  have hsq := pow_le_pow_left₀ hLowerLe3 hv1 2
  rw [gridNode_mul hh, gridNode_mul hh, embed_target, selectedShiftedBase_self, selectedShiftedBase_rev, Nat.cast_succ, add_div,
    add_sub_right_comm, ← one_div_pow]
  generalize 1 / (m : ℝ) = μ at *
  generalize ((a : ℕ) : ℝ) / m - 1 = x
  cases b
  · rw [if_neg Bool.false_ne_true, neg_one_mul, neg_sub]
    refine le_trans ?_ (sub_le_sub (abs_sub_le_dist_pointToModel ..) (dist_pointToModel_le_of_half_le _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, sub_neg_eq_add, neg_neg, abs_one,
        abs_of_nonneg (by linarith : 0 ≤ μ + 1)] <;> linarith
  · rw [if_pos rfl, one_mul]
    refine le_trans ?_ (sub_le_sub (abs_sub_le_dist_pointToModel ..) (dist_pointToModel_le_of_half_le _ _ _ ?_)) <;>
      simp only [add_sub_add_left_eq_sub, sub_add_cancel_left, abs_neg, abs_one, abs_sub_comm μ 1,
        abs_of_nonneg (by linarith : 0 ≤ 1 - μ)] <;> linarith

end AuxiliaryTheory.TensorWordExpansion.CellGrid
