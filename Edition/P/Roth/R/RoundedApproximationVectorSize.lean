/- Reading edition
Bounds the maximum absolute coordinate of a rounded approximation vector using the
denominator, field degree and exponential of the original tuple height.
-/

module
public import P.Roth.S.SimultaneousApproximationStatements
public import P.Roth.C.CoordinateFormReplacementBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem exp_degree_height_eq_relative_height {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) = relativeMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < relativeMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (one_le_relativeLogHeight_cons_one α)
  have hh : (Module.finrank ℚ F : ℝ) * formHeight2 α = Real.log (relativeMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [formHeight2, absoluteLogProjectiveHeight]
    field_simp
  rw [hh, Real.exp_log hR]

theorem abs_embedding_le_relative_height (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ relativeMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ infiniteNorm2 w₀ x := by
    unfold infiniteNorm2
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : infiniteNorm2 w₀ x ≤ infiniteNorm2 w₀ x ^ w₀.mult :=
    le_self_pow₀ (one_le_infiniteNorm_cons_one w₀ α) InfinitePlace.mult_ne_zero
  have h3 : infiniteNorm2 w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, infiniteNorm2 w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => infiniteNorm2 w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (one_le_infiniteNorm_cons_one w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infiniteNorm_cons_one w α))
  have h4 : ∏ w : InfinitePlace F, infiniteNorm2 w x ^ w.mult ≤ relativeMultiplicativeHeight x := by
    unfold relativeMultiplicativeHeight
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (one_le_infiniteNorm_cons_one w α)) _)
      (one_le_finprod fun v => one_le_finiteNorm_cons_one v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))

theorem abs_round_le_add_half (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith

theorem rounded_vector_size_le : RoundedVectorSupNormBound := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) = relativeMultiplicativeHeight (Fin.cons 1 α : Fin (n + 1) → F) :=
    exp_degree_height_eq_relative_height α
  have hExpGeOne : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) := by
    rw [hE]; exact one_le_relativeLogHeight_cons_one α
  have hAbsOneLe : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold intSupNorm
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [roundedApproximationVector, Fin.cons_zero]
    nlinarith
  · simp only [roundedApproximationVector, Fin.cons_succ]
    have h1 := abs_round_le_add_half ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) := by
      rw [hE]; exact abs_embedding_le_relative_height σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * formHeight2 α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith

end ArithmeticCore.Roth2.Subspace2
