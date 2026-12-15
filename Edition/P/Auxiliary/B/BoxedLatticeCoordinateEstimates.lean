/- Reading edition
Defines integer lattice coordinates and bounds distances within a square, including the
error between boxed fine coordinates and their corresponding coarse coordinates.
-/

module

public import P.Auxiliary.S.ShiftedLatticeBoxAveraging

@[expose] public section

open Finset

namespace AuxiliaryTheory

namespace TensorWordExpansion

namespace ShiftedBoxes

variable {g κ h s : ℕ}

def fineCoordinates (e : GridEdge g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def base_proof (e : Compatibility κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def gradedFamily (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_box_iff2 {p : ℤ × ℤ} :
    p ∈ gradedFamily κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [gradedFamily, mem_Icc, Prod.le_def]

theorem dist_le_of_mem_square {p q : ℤ × ℤ} (hp : p ∈ gradedFamily κ) (hq : q ∈ gradedFamily κ) :
    dist (stageFactor p) (stageFactor q) ≤ 4 * κ := by
  rw [mem_box_iff2] at hp hq
  have := dist_stageFactor_le_of_coord_le (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem base_mem_square (e : Compatibility κ) : base_proof e ∈ gradedFamily κ := by
  have := e.2.2.2
  simp only [mem_box_iff2, base_proof]
  split_ifs <;> omega

theorem dist_paired_base_eq (i : Fin 2) (j : Fin κ) : dist (stageFactor (base_proof (i, true,
    j))) (stageFactor (base_proof (i, false, j))) = κ := by
  refine dist_stageFactor_eq_of_coord_eq ?_ ?_
  · simp [base_proof]
  · simp only [base_proof, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_fine_coordinates_mem_square (hs : s < h) (e : GridEdge (κ * h)) : box h s (fineCoordinates e) ∈ gradedFamily κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [mem_box_iff2]
  refine ⟨⟨le_boxCoord_of_mul_le hh ?_, le_boxCoord_of_mul_le hh ?_⟩, boxCoord_le_of_le_mul hs ?_,
      boxCoord_le_of_le_mul hs ?_⟩ <;> simp only [fineCoordinates, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem abs_box_coordinate_sub_le_one (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |boxCoord h s t - m| ≤ 1 := by
  have affine_height_le_projection_add_const : m ≤ boxCoord h s t := le_boxCoord_of_mul_le (by omega) h₁
  have affine_height_linear_forms_le_add_const : boxCoord h s t ≤ m + 1 := boxCoord_le_of_le_mul hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_box_fine_base_le_one (hs : s < h) (e : Compatibility (κ * h)) :
    dist (stageFactor (box h s (fineCoordinates (boundaryEdge e)))) (stageFactor (base_proof (coarsenBoundary e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have affine_height_le_projection_add_const : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have affine_height_linear_forms_le_add_const : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, hCoordEq, hbase⟩ : ∃ a : ℤ,
      fineCoordinates (boundaryEdge (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      base_proof (coarsenBoundary (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [fineCoordinates, boundaryEdge], rfl⟩
  have := dist_stageFactor_le_of_coord_le (p := box h s (fineCoordinates (boundaryEdge (i, c, j)))) (q :=
      base_proof (coarsenBoundary (i, c, j))) (m := 1)
    (abs_box_coordinate_sub_le_one hs ?_ ?_) (abs_box_coordinate_sub_le_one hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [hCoordEq, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end ShiftedBoxes

end TensorWordExpansion

end AuxiliaryTheory
