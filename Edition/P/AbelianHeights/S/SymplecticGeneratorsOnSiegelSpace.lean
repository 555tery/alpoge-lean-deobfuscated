/- Reading edition
Shows that integral upper shears, unimodular block lifts and a partial inversion are
symplectic, and computes their Möbius actions on period matrices, including the automorphy
determinant τ00 for the inversion.
-/

module
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpace
public import P.AbelianHeights.R.ReducedChartPartialInversion
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def elementaryTranslation (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def unimodularSymplecticLift (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def partialInversionSymplectic (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma single_map_intCast {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma single_zero_mul_self {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem translationMatrix_mem_symplectic (k : ℤ) : elementaryTranslation g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [elementaryTranslation, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem mobius_translationMatrix (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    symplecticMobius (elementaryTranslation g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [symplecticMobius, automorphyFactor3, elementaryTranslation, single_map_intCast]

private lemma inv_map_inv_intCast_eq {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem unimodularSymplecticLift_mem {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    unimodularSymplecticLift U ∈ symplecticGroup (Fin g) ℤ := by
  rw [unimodularSymplecticLift, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem mobius_unimodularSymplecticLift {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticMobius (unimodularSymplecticLift U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [symplecticMobius, automorphyFactor3, unimodularSymplecticLift, inv_map_inv_intCast_eq hU, Matrix.transpose_map]

theorem partialInversionSymplectic_mem : partialInversionSymplectic g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [partialInversionSymplectic, SymplecticGroup.fromBlocks_mem_iff]
  have hE := single_zero_mul_self (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma automorphy_partialInversion_eq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    automorphyFactor3 (partialInversionSymplectic g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [automorphyFactor3, partialInversionSymplectic, single_map_intCast, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [automorphyFactor3, partialInversionSymplectic, single_map_intCast, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma partialInversion_numerator_eq (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (partialInversionSymplectic g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (partialInversionSymplectic g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [partialInversionSymplectic, single_map_intCast, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [partialInversionSymplectic, single_map_intCast, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem det_automorphy_partialInversion (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (automorphyFactor3 (partialInversionSymplectic g) τ).det = τ 0 0 := by
  rw [automorphy_partialInversion_eq, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem mobius_partialInversion {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    symplecticMobius (partialInversionSymplectic g) τ = partialInversionMatrix τ := by
  have hDetAux4 : IsUnit (automorphyFactor3 (partialInversionSymplectic g) τ).det := by
    rw [det_automorphy_partialInversion]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : partialInversionMatrix τ * automorphyFactor3 (partialInversionSymplectic g) τ =
      (partialInversionSymplectic g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (partialInversionSymplectic g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [automorphy_partialInversion_eq, partialInversion_numerator_eq]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [partialInversionMatrix, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [symplecticMobius, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ hDetAux4]

end ArithmeticCore.AbelianHeights2
