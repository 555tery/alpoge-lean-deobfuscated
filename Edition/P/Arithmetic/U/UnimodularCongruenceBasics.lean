/- Reading edition
Expands entries of an integer congruence transform as double sums, shows unimodular
congruence preserves positive definiteness, and relates swapping columns to swapping
diagonal entries, toward existence of reduced forms.
-/

module
public import P.Arithmetic.M.MinimalDiagonalUnderUnimodularCongruence
public import P.Arithmetic.U.UnimodularFirstRowReduction
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public section

namespace ArithmeticCore.HeightUnderFieldExtension

open Matrix

private theorem congr_apply_eq_sum {n : Type*} [Fintype n] (U : Matrix n n ℤ) (Y : Matrix n n ℝ) (i j : n) :
    integralCongruence U Y i j = ∑ l, (∑ k, (U k i : ℝ) * Y k l) * (U l j : ℝ) := by
  simp [integralCongruence, mul_apply]

theorem posDef_congr_of_unimodular {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef)
    {U : Matrix n n ℤ} (hU : IsUnit U.det) : (integralCongruence U Y).PosDef := by
  have hDetAux4 : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) U).symm
  have hNonzero : (U.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [hDetAux4]
    exact Int.cast_ne_zero.mpr hU.ne_zero
  unfold ArithmeticCore.HeightUnderFieldExtension.integralCongruence
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hY.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hNonzero)

private theorem congr_swap_diag {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℤ)
    (Y : Matrix n n ℝ) (a b : n) :
    integralCongruence (M * (Equiv.swap a b).permMatrix ℤ) Y a a = integralCongruence M Y b b := by
  rw [integral_congruence_mul2, congr_apply_eq_sum]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_eq_iff]

theorem exists_unimodular_reduced_form {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ IsTriangularReduced (integralCongruence U Y) := by
  induction g with
  | zero =>
    refine ⟨1, by simp, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ?_⟩
    ext i
    exact i.elim0
  | succ g ih =>
    obtain ⟨U₁, hU₁, hMin2⟩ := exists_unimodular_min_diag hY 0
    have hYSpec2 : (integralCongruence U₁ Y).PosDef := posDef_congr_of_unimodular hY hU₁
    obtain ⟨W, hW, hWSpec10⟩ := ih (PosDef2.schurComplementZero hYSpec2)
    have h0 : 0 < integralCongruence U₁ Y 0 0 := hYSpec2.diag_pos
    obtain ⟨V, hV, -, hVSpec10, hVCompat2, hVConclusion⟩ := exists_unimodular_reducing_first_row hYSpec2.isHermitian.isSymm h0 W hW
    have hUV : integralCongruence (U₁ * V) Y = integralCongruence V (integralCongruence U₁ Y) := integral_congruence_mul2 _ _ _
    have hPos29 : (integralCongruence V (integralCongruence U₁ Y)).PosDef := posDef_congr_of_unimodular hYSpec2 hV
    refine ⟨U₁ * V, by rw [det_mul]; exact hU₁.mul hV, ?_⟩
    rw [hUV]
    refine IsTriangularReduced.of_schurComplement hPos29.isHermitian.isSymm (hVSpec10 ▸ h0) (hVConclusion ▸ hWSpec10)
      (fun j => by rw [hVSpec10]; exact hVCompat2 j) ?_
    intro hg
    have hP : IsUnit (U₁ * V * (Equiv.swap (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)).permMatrix ℤ).det := by
      rw [det_mul, det_mul, det_permutation]
      exact (hU₁.mul hV).mul (Units.isUnit _)
    have hswap := hMin2 _ hP
    rw [congr_swap_diag, hUV] at hswap
    have hsym := hPos29.isHermitian.isSymm.apply (0 : Fin (g + 1)) (Fin.succ ⟨0, hg⟩)
    have hr := hVCompat2 ⟨0, hg⟩
    have hst : schurComplementZero (integralCongruence V (integralCongruence U₁ Y)) ⟨0, hg⟩ ⟨0, hg⟩ =
        integralCongruence V (integralCongruence U₁ Y) (Fin.succ ⟨0, hg⟩) (Fin.succ ⟨0, hg⟩) -
          integralCongruence V (integralCongruence U₁ Y) (Fin.succ ⟨0, hg⟩) 0 * integralCongruence V
              (integralCongruence U₁ Y) 0 (Fin.succ ⟨0, hg⟩) /
            integralCongruence V (integralCongruence U₁ Y) 0 0 := rfl
    rw [hst, hVSpec10]
    rw [hsym] at hst ⊢
    set a := integralCongruence U₁ Y 0 0
    set t := integralCongruence V (integralCongruence U₁ Y) 0 (Fin.succ ⟨0, hg⟩)
    obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
    have hTMul : t * t / a ≤ a / 4 := by
      rw [div_le_iff₀ h0]
      nlinarith
    linarith

end ArithmeticCore.HeightUnderFieldExtension
