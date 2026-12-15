/- Reading edition
Derives a plane model bound for genus at least two using six iterations of the growth
function jump to absorb the auxiliary factors.
-/

module
public import P.Arithmetic.S.SizeScaledIntegralBasisExistence
public import P.Vojta.C.ComputableGrowthJumps
public import P.Arithmetic.P.PlaneModelFromHeightBoundedBasis
public import P.Arithmetic.U.UniformPlaneHeightFromBasisControl
import all P.Arithmetic.U.UniformPlaneHeightFromBasisControl

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem jump_mul_iterate_mul_factorial_succ_le {G : ℕ → ℕ} (hG : Good G) (g d : ℕ) :
    jump2^[4] G (g + d) * G^[30] (g + d) * ((gridCoefficientBound g).factorial + 1) ≤ jump2^[6] G (g + d) := by
  have hH := hG.jump_iterate_step_bounded 5
  have h1 : jump2^[4] G (g + d) ≤ (jump2^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.le_jump_iterate_of_le_count (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (jump2^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ jump2 G (g + d) := hG.le_jump_of_billion_iterates (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.le_jump_iterate_of_le_count (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.add_one_le_iterate_succ (hH.factorial_le_growth (eight_mul_degree_fourth_le_iterate hH
      (hH.of_le2 0 (Nat.le_add_right g d))))
  exact hG.le_next_jump_of_billion_iterates (by norm_num) (hH.val_prod_le_add (hH.up (hH.val_prod_le_add h1 h2) (by norm_num)) h3)

theorem plane_model_bound_of_six_jumps {G : ℕ → ℕ} (hG : Good G) (h : UniformDatumThreshold G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    PlaneHeightBoundForGenusDegree g d (jump2^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', hSizeControl, hNonconst2, hsize⟩ := exists_enlargement_avoiding_small_ints (gridCoefficientBound g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    exists_integral_spanning_basis hg F hd K L hgen S' fun l hl => hS l fun h => hl (hSizeControl h)
  obtain ⟨e', heBound2⟩ := h.exists_basis_of_controlled_size (X := Datum3.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) hNonconst2 ⟨J, e, he⟩
  have hpPow : HasPlaneModel2 F K (8 * g - 8)
      ((jump2^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * conductorSize2 F S')) :=
    heBound2.toIsHeightBoundedBasis.has_plane_model_of_bounded_basis hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine hpPow.mono ?_
  have h1 := one_le_conductor_size S'
  have h2 := one_le_conductor_size S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.one_le_bound3 (i := 29)
  have hlog : 1 + Real.log (gridCoefficientBound g).factorial ≤ (((gridCoefficientBound g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (gridCoefficientBound g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((jump2^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * conductorSize2 F S')
      ≤ (jump2^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((gridCoefficientBound g).factorial + 1 : ℕ) : ℝ) * conductorSize2 F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right hlog (by linarith))
    _ = ((jump2^[4] G (g + d) * G^[30] (g + d) * ((gridCoefficientBound g).factorial + 1) : ℕ) : ℝ) * conductorSize2 F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (jump_mul_iterate_mul_factorial_succ_le hG g d)) (by linarith)

end ArithmeticCore.FrobeniusProjectiveFiltration
