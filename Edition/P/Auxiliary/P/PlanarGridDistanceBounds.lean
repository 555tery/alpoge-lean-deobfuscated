/- Reading edition
Bounds planar grid coordinates and distances, computes the coordinate distance from a cell
center to an incident edge, and bounds the corner diagonal sum by 8√2.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts
public import P.Auxiliary.T.TensorValuationDistanceInequalities

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion.GridGeometry
variable {g m : ℕ}

theorem dist_le_sum_abs_sub (a b : EuclideanPlane) : dist a b ≤ |a 0 - b 0| + |a 1 - b 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg (abs_nonneg (a 0 - b 0)) (abs_nonneg (a 1 - b 1))]

private theorem abs_shifted_div_le_two {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 * g) : |-1 + x / g| ≤ 2 := by
  have h1 : 0 ≤ x / g := by positivity
  have h2 : x / g ≤ 2 := div_le_of_le_mul₀ (Nat.cast_nonneg g) zero_le_two h
  rw [abs_le]
  constructor <;> linarith

private theorem twice_fin_add_one_le (j : Fin g) : 2 * (j : ℝ) + 1 ≤ 2 * g := by
  have : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.2
  linarith

theorem abs_cellCenter_coord_le (s : ImportedHeightTransferSite g) (i : Fin 2) : |cellCenter s i| ≤ 2 :=
  abs_shifted_div_le_two (by positivity) (twice_fin_add_one_le (s i))

theorem abs_edgePoint_coord_le (e : GridEdge g) (i : Fin 2) : |edgeMidpoint e i| ≤ 2 := by
  have h : (e.2.1 : ℝ) ≤ g := by exact_mod_cast e.2.1.is_le
  simp only [edgeMidpoint]
  split_ifs
  · exact abs_shifted_div_le_two (by positivity) (by linarith)
  · exact abs_shifted_div_le_two (by positivity) (twice_fin_add_one_le e.2.2)

theorem cellCenter_edgePoint_l1_dist (s : ImportedHeightTransferSite g) (l : CellSide) :
    |cellCenter s 0 - edgeMidpoint (cellEdge s l) 0| + |cellCenter s 1 - edgeMidpoint (cellEdge s l) 1| = 1 / g := by
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  have fwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * (x + 1) / g| = 1 / g := fun x => by
    rw [abs_sub_comm, ← abs_of_nonneg hg]; congr 1; ring
  have bwd : ∀ x : ℝ, |(2 * x + 1) / g - 2 * x / g| = 1 / g := fun x => by
    rw [← abs_of_nonneg hg]; congr 1; ring
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> simp [cellCenter, edgeMidpoint, cellEdge, -one_div, fwd, bwd]

theorem abs_gridPoint_coord_le (p : ExtendedGridPoint m) (i : Fin 2) : |extendedGridEmbedding p i| ≤ 2 := by
  have h : (p i : ℝ) ≤ 4 * m := by exact_mod_cast (p i).is_le
  have h1 : 0 ≤ (p i : ℝ) / m := by positivity
  have h2 : (p i : ℝ) / m ≤ 4 := div_le_of_le_mul₀ (Nat.cast_nonneg m) zero_le_four h
  simp only [extendedGridEmbedding]
  rw [abs_le]
  constructor <;> linarith

theorem gridPoint_corner (hm : 0 < m) (a b : Bool) :
    extendedGridEmbedding (gridCorner m a b) = !₂[if a then 2 else -2, if b then 2 else -2] := by
  have : (m : ℝ) ≠ 0 := by positivity
  ext i
  fin_cases i <;> cases a <;> cases b <;> simp [extendedGridEmbedding, gridCorner, this] <;> norm_num

def centerPoint (m : ℕ) : ExtendedGridPoint m := fun _ => ⟨2 * m, by omega⟩

theorem center_dist_le_four (hm : 0 < m) {d : ExtendedGridPoint m → ExtendedGridPoint m →
    ℝ} (hd : BoundedOffDiagonals d) (p : ExtendedGridPoint m) : d (centerPoint m) p ≤ 4 := by
  have h0 : ∀ i, extendedGridEmbedding (centerPoint m) i = 0 := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [extendedGridEmbedding, centerPoint, this]
  refine (hd _ _ fun a b h => ?_).trans ((dist_le_sum_abs_sub _ _).trans ?_)
  · have := congrArg (fun pairValue => (pairValue.1 0 : ℕ)) h
    cases a <;> simp [centerPoint, gridCorner] at this <;> omega
  · rw [h0, h0, zero_sub, zero_sub, abs_neg, abs_neg]
    linarith [abs_gridPoint_coord_le p 0, abs_gridPoint_coord_le p 1]

private theorem gridCorner_injective (hm : 0 < m) {a b a' b' : Bool} (h : gridCorner m a b = gridCorner m a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun p => (p 0 : ℕ)) h
  have h1 := congrArg (fun p => (p 1 : ℕ)) h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [gridCorner] at h0 h1 ⊢ <;> omega

private theorem adjacent_corner_dist_le_four (hm : 0 < m) {d : ExtendedGridPoint m → ExtendedGridPoint m →
    ℝ} (hd : BoundedOffDiagonals d) {a b a' b' : Bool}
    (h : a = a' ∨ b = b') : d (gridCorner m a b) (gridCorner m a' b') ≤ 4 := by
  refine (hd _ _ fun a₀ b₀ h₀ => ?_).trans ((dist_le_sum_abs_sub _ _).trans ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h₀
    obtain ⟨rfl, rfl⟩ := gridCorner_injective hm h1
    obtain ⟨rfl, rfl⟩ := gridCorner_injective hm h2
    simp at h
  · rw [gridPoint_corner hm, gridPoint_corner hm]
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp at h ⊢ <;> norm_num

theorem diagonal_sum_le_eight_mul_sqrt_two (hm : 0 < m) (F : TensorValuation (ExtendedGridPoint m)) (hd :
    BoundedOffDiagonals F.d) : diagonalCost F.d ≤ 8 * √2 := by
  have sq : ∀ {a b a' b' : Bool}, a = a' ∨ b = b' → F.d (gridCorner m a b) (gridCorner m a' b') ^ 2 ≤ 4 ^ 2 := fun h =>
    pow_le_pow_left₀ (F.d_nonneg ..) (adjacent_corner_dist_le_four hm hd h) 2
  have hq := F.distance_bounds (gridCorner m true true) (gridCorner m true false) (gridCorner m false false) (gridCorner m false true)
  have h1 := sq (a := true) (b := true) (a' := true) (b' := false) (.inl rfl)
  have h2 := sq (a := true) (b := false) (a' := false) (b' := false) (.inr rfl)
  have h3 := sq (a := false) (b := false) (a' := false) (b' := true) (.inl rfl)
  have h4 := sq (a := false) (b := true) (a' := true) (b' := true) (.inr rfl)
  unfold diagonalCost
  generalize F.d (gridCorner m true true) (gridCorner m false false) = x at hq ⊢
  generalize F.d (gridCorner m true false) (gridCorner m false true) = y at hq ⊢
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [sq_nonneg (x - y)]

end TensorWordExpansion.GridGeometry

end AuxiliaryTheory
