/- Reading edition
Develops coordinates for cell centres, edge midpoints and boundary targets of a planar
square grid, with Euclidean distance estimates comparing fine and coarse grids and a
signed distance drop bound.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts

@[expose] public section

open Finset

namespace AuxiliaryTheory.TensorWordExpansion.GridDistortion

noncomputable def point2 (i : Fin 2) (x y : ℝ) : EuclideanPlane := WithLp.toLp 2 fun j => if j = i then x else y

theorem abs_pointToModel_le_two (i : Fin 2) {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (j : Fin 2) : |point2 i x y j| ≤ 2 := by
  simp only [point2]
  split_ifs <;> assumption

theorem l1_dist_pointToModel_first (i : Fin 2) (x x' y : ℝ) :
    |point2 i x y 0 - point2 i x' y 0| + |point2 i x y 1 - point2 i x' y 1| = |x - x'| := by
  fin_cases i <;> simp [point2]

theorem dist_pointToModel_eq (i : Fin 2) (x y x' y' : ℝ) :
    dist (point2 i x y) (point2 i x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  fin_cases i <;> simp [point2, EuclideanSpace.dist_eq, Real.dist_eq, add_comm]

theorem abs_sub_le_dist_pointToModel (i : Fin 2) (x y x' y' : ℝ) : |x - x'| ≤ dist (point2 i x y) (point2 i x' y') := by
  rw [dist_pointToModel_eq]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem dist_pointToModel_le_add (i : Fin 2) (x y x' y' : ℝ) : dist (point2 i x y) (point2 i x' y') ≤ |x - x'| + |y - y'| := by
  rw [dist_pointToModel_eq, Real.sqrt_le_left (by positivity), add_sq, sq_abs, sq_abs]
  linarith [mul_nonneg (abs_nonneg (x - x')) (abs_nonneg (y - y'))]

theorem dist_pointToModel_le_of_half_le (i : Fin 2) {x x' : ℝ} (y y' : ℝ) (hx : 1 / 2 ≤ |x - x'|) :
    dist (point2 i x y) (point2 i x' y') ≤ |x - x'| + (y - y') ^ 2 := by
  rw [dist_pointToModel_eq, Real.sqrt_le_left (by positivity), add_sq, sq_abs]
  nlinarith [sq_nonneg (y - y'), sq_nonneg ((y - y') ^ 2)]

variable {g m h : ℕ}

noncomputable def gridNode2 (g n : ℕ) : ℝ := -1 + 2 * (n : ℝ) / g

noncomputable def mid (g n : ℕ) : ℝ := -1 + (2 * (n : ℝ) + 1) / g

theorem abs_gridNode_le_two {n : ℕ} (hn : n ≤ g) : |gridNode2 g n| ≤ 2 := by
  have h0 : 0 ≤ 2 * (n : ℝ) / g := by positivity
  have h1 : 2 * (n : ℝ) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    gcongr
  rw [gridNode2, abs_le]
  constructor <;> linarith

theorem abs_mid_le_two (n : Fin g) : |mid g n| ≤ 2 := by
  have h0 : 0 ≤ (2 * (n : ℝ) + 1) / g := by positivity
  have h1 : (2 * (n : ℝ) + 1) / g ≤ 2 := by
    refine div_le_of_le_mul₀ (by positivity) zero_le_two ?_
    have : (n : ℝ) + 1 ≤ g := by exact_mod_cast n.2
    linarith
  rw [mid, abs_le]
  constructor <;> linarith

theorem mid_sub_gridNode (g n : ℕ) : mid g n - gridNode2 g n = 1 / g := by
  rw [mid, gridNode2]; ring

theorem mid_sub_gridNode_succ (g n : ℕ) : mid g n - gridNode2 g (n + 1) = -(1 / g) := by
  rw [mid, gridNode2]; push_cast; ring

theorem gridNode_mul (hh : 0 < h) (a : ℕ) : gridNode2 (2 * m * h) (a * h) = a / m - 1 := by
  have : (h : ℝ) ≠ 0 := by positivity
  rw [gridNode2]; push_cast
  rcases eq_or_ne (m : ℝ) 0 with hm | hm
  · simp [hm]
  · field_simp; ring

theorem mid_sub_coarse_mem_Icc (n : Fin (2 * m * h)) :
    mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) ∈ Set.Icc (0 : ℝ) (1 / m) := by
  have hg : 0 < 2 * m * h := n.pos
  have hh : 0 < h := Nat.pos_of_mul_pos_left hg
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by nlinarith [Nat.pos_of_mul_pos_right hg])
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hn : (n : ℝ) = h * (n.divNat : ℕ) + (n % h : ℕ) := by exact_mod_cast (Nat.div_add_mod n h).symm
  have hk : ((n % h : ℕ) : ℝ) + 1 ≤ h := by exact_mod_cast Nat.mod_lt n hh
  have e : mid (2 * m * h) n - ((n.divNat : ℕ) / m - 1) = (2 * (n % h : ℕ) + 1) / (2 * m * h) := by
    rw [mid, hn]; push_cast; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hm]
  nlinarith

def axisPoint (i : Fin 2) (x r : Fin g) : ImportedHeightTransferSite g := fun j => if j = i then x else r

@[simp] theorem selectedShiftedBase_self (i : Fin 2) (x r : Fin g) : axisPoint i x r i = x := ite_eq_left rfl

@[simp] theorem selectedShiftedBase_rev (i : Fin 2) (x r : Fin g) : axisPoint i x r i.rev = r := by
  fin_cases i <;> rfl

theorem coarsen_selectedShiftedBase {a : ℕ} (i : Fin 2) (x r : Fin (a * h)) : leadingCoefficientSpace (axisPoint i x r) =
    axisPoint i x.divNat r.divNat := by
  funext j
  simp only [leadingCoefficientSpace, axisPoint]
  split_ifs <;> rfl

theorem sum_eq_sum_selectedShiftedBase (i : Fin 2) (f : ImportedHeightTransferSite g → ℝ) : ∑ s, f s = ∑ r, ∑ x, f (axisPoint i x r) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun s => (s i.rev, s i), fun p => axisPoint i p.2 p.1, fun s => ?_, fun p => ?_⟩ _ _
    fun s => congrArg f ?_
  · funext j; fin_cases i <;> fin_cases j <;> rfl
  · simp
  · funext j; fin_cases i <;> fin_cases j <;> rfl

theorem cellCenter_eq_pointToModel (s : ImportedHeightTransferSite g) (i : Fin 2) : cellCenter s =
    point2 i (mid g (s i)) (mid g (s i.rev)) := by
  ext j; fin_cases i <;> fin_cases j <;> rfl

theorem edgeMidpoint_eq_pointToModel (e : GridEdge g) : edgeMidpoint e = point2 e.1 (gridNode2 g e.2.1) (mid g e.2.2) := rfl

theorem edgeMidpoint_cellEdge_eq (s : ImportedHeightTransferSite g) (i : Fin 2) (b : Bool) :
    edgeMidpoint (cellEdge s (i, b)) = point2 i (gridNode2 g (if b then s i + 1 else s i)) (mid g (s i.rev)) := by
  cases b <;> rfl

theorem abs_cellCenter_coord_le (s : ImportedHeightTransferSite g) (j : Fin 2) : |cellCenter s j| ≤ 2 := abs_mid_le_two (s j)

theorem abs_edgePoint_coord_le (e : GridEdge g) (j : Fin 2) : |edgeMidpoint e j| ≤ 2 :=
  abs_pointToModel_le_two _ (abs_gridNode_le_two (Nat.lt_succ_iff.1 e.2.1.2)) (abs_mid_le_two _) j

theorem embed_target (α : ImportedHeightTransferSite (2 * m)) (i : Fin 2) (b : Bool) : extendedGridEmbedding (target α (i, b)) =
    point2 i ((α i : ℕ) / m - 1 + if b then 1 else -1) ((α i.rev : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := (α i).pos; omega)
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [extendedGridEmbedding, target, point2] <;> field_simp <;> ring

theorem embedding_boundaryTarget_eq (e : Compatibility (2 * m)) :
    extendedGridEmbedding (boundaryTarget e) = point2 e.1 (if e.2.1 then 1 else -1) ((e.2.2 : ℕ) / m - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := e.2.2.pos; omega)
  obtain ⟨i, b, r⟩ := e
  ext j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [extendedGridEmbedding, boundaryTarget, point2] <;> field_simp <;> ring

theorem edgeMidpoint_boundaryEdge_eq (e : Compatibility g) : edgeMidpoint (boundaryEdge e) =
    point2 e.1 (if e.2.1 then 1 else -1) (mid g e.2.2) := by
  have hg : (g : ℝ) ≠ 0 := by exact_mod_cast e.2.2.pos.ne'
  obtain ⟨i, b, r⟩ := e
  rw [edgeMidpoint_eq_pointToModel]
  cases b
  · simp [boundaryEdge, gridNode2]
  · simp only [boundaryEdge, gridNode2, ite_true, Fin.val_last, mul_div_cancel_right₀ _ hg]
    norm_num

theorem dist_boundaryEdge_coarsen_le (e : Compatibility (2 * m * h)) : dist (edgeMidpoint (boundaryEdge e))
    (extendedGridEmbedding (boundaryTarget (coarsenBoundary e))) ≤ 1 / m := by
  have hWitness := mid_sub_coarse_mem_Icc e.2.2
  have hSignShiftEq : extendedGridEmbedding (boundaryTarget (coarsenBoundary e)) = point2 e.1 (if e.2.1 then 1 else -1)
      ((e.2.2.divNat : ℕ) / m - 1) :=
    embedding_boundaryTarget_eq _
  rw [edgeMidpoint_boundaryEdge_eq, hSignShiftEq]
  refine (dist_pointToModel_le_add ..).trans ?_
  rw [sub_self, abs_zero, zero_add, abs_of_nonneg hWitness.1]
  exact hWitness.2

theorem abs_dist_cellCenter_target_sub_one_le2 (s : ImportedHeightTransferSite (2 * m * h)) (l : CellSide) :
    |dist (cellCenter s) (extendedGridEmbedding (target (leadingCoefficientSpace s) l)) - 1| ≤ 2 / m := by
  obtain ⟨i, b⟩ := l
  have hu := mid_sub_coarse_mem_Icc (s i)
  have hWitness := mid_sub_coarse_mem_Icc (s i.rev)
  rw [cellCenter_eq_pointToModel s i, embed_target]
  simp only [leadingCoefficientSpace]
  generalize mid _ (s i) = x at *
  generalize mid _ (s i.rev) = y at *
  generalize (((s i).divNat : ℕ) : ℝ) / m - 1 = a at *
  generalize (((s i.rev).divNat : ℕ) : ℝ) / m - 1 = β at *
  have hb : |(if b then 1 else -1 : ℝ)| = 1 := by cases b <;> simp
  generalize (if b then 1 else -1 : ℝ) = σ at *
  have h1 := abs_sub_le_dist_pointToModel i x y (a + σ) β
  have h2 := dist_pointToModel_le_add i x y (a + σ) β
  have h3 : |(|x - (a + σ)| - 1)| ≤ x - a := by
    rw [← hb, abs_sub_comm x]
    refine (abs_abs_sub_abs_le _ _).trans_eq ?_
    rw [show a + σ - x - σ = -(x - a) by ring, abs_neg, abs_of_nonneg hu.1]
  rw [abs_of_nonneg hWitness.1] at h2
  rw [abs_le] at h3 ⊢
  have h4 : (2 : ℝ) / m = 1 / m + 1 / m := by ring
  constructor <;> linarith [hu.1, hu.2, hWitness.1, hWitness.2]

theorem signed_dist_drop_ge (hm : 2 ≤ m) (i : Fin 2) (b : Bool) (a : Fin (2 * m)) (r : Fin (2 * m * h)) :
    1 / m - 1 / m ^ 2 ≤ (if b then 1 else -1 : ℝ) *
      (dist (point2 i (gridNode2 (2 * m * h) (a * h)) (mid (2 * m * h) r)) (extendedGridEmbedding (target
          (axisPoint i a r.divNat) (i, b))) -
        dist (point2 i (gridNode2 (2 * m * h) ((a + 1) * h)) (mid (2 * m * h) r))
          (extendedGridEmbedding (target (axisPoint i a r.divNat) (i, b)))) := by
  have hh : 0 < h := Nat.pos_of_mul_pos_left r.pos
  have hWitness := mid_sub_coarse_mem_Icc r
  have hm0 : (0 : ℝ) ≤ 1 / m := by positivity
  have hInvMLeHalf : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  rw [embed_target, gridNode_mul hh, gridNode_mul hh, selectedShiftedBase_self, selectedShiftedBase_rev,
      Nat.cast_succ, add_div, ← one_div_pow]
  generalize mid _ r = y at *
  generalize ((r.divNat : ℕ) : ℝ) / m - 1 = β at *
  generalize ((a : ℕ) : ℝ) / m = x
  generalize (1 : ℝ) / m = μ at *
  have hsq : (y - β) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hWitness.1 hWitness.2 2
  cases b
  · have e₁ : |x - 1 - (x - 1 + -1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + -1)| = 1 + μ := by rw [abs_of_nonneg] <;> linarith
    have h₁ := dist_pointToModel_le_of_half_le i y β ((by norm_num      : (1 : ℝ) / 2 ≤ 1).trans e₁.ge)
    have h₂ := abs_sub_le_dist_pointToModel i (x + μ - 1) y (x - 1   + -1) β
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have e₁ : |x - 1 - (x - 1 + 1)| = 1 := by norm_num
    have e₂ : |x + μ - 1 - (x - 1 + 1)| = 1 - μ := by rw [abs_of_nonpos] <;> linarith
    have h₁ := abs_sub_le_dist_pointToModel i (x - 1) y (x - 1 +    1) β
    have h₂ := dist_pointToModel_le_of_half_le i y β ((by linarith     : (1 : ℝ) / 2 ≤ 1 - μ).trans e₂.ge)
    simp only [ite_true]
    linarith

end AuxiliaryTheory.TensorWordExpansion.GridDistortion
