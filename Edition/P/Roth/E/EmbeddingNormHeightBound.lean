/- Reading edition
Proves that max(1, |σ(α)|) for a complex embedding σ is bounded by the exponential of the
field degree times the form height of α.
-/

module
public import P.Roth.P.PolynomialApproximationEstimates
public import P.Roth.B.BasicHeightLowerBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem max_one_norm_le_exp_height : EmbeddingHeightBound := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ relativeLogHeight2 x := one_le_relative_log_height_of_apply_eq_one x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 ![α]) = relativeLogHeight2 x := by
    unfold formHeight2 affineHeight2
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infiniteNorm2 w x := fun w => by
    unfold infiniteNorm2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finiteNorm2 v x := fun v => by
    unfold finiteNorm2
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infiniteNorm2 w x := by
    unfold infiniteNorm2
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have hPowBound8 : infiniteNorm2 w x ≤ infiniteNorm2 w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have hRest : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infiniteNorm2 w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have hProdBound : infiniteNorm2 w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infiniteNorm2 w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans hPowBound8)) hRest
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finiteNorm2 v x := one_le_finprod hF
  unfold relativeLogHeight2
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infiniteNorm2 w' x ^ w'.mult := hw.trans (hPowBound8.trans hProdBound)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end ArithmeticCore.Roth2.Subspace2
