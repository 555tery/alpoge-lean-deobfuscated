/- Reading edition
Bounds the logarithm of the norm of a complex embedding by isolating its infinite place
contribution to the number field height.
-/

module
public import P.Arithmetic.B.BinaryFormReductionImplications

@[expose] public section

noncomputable section

namespace ArithmeticCore.BinaryFormReduction

open Real Module NumberField StatementData

namespace EmbeddingLogHeightBound

variable {L : Type} [Field L] [NumberField L]

theorem finrank_mul_ht_eq_log_height (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem weighted_posLog_le_logHeight (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem log_norm_embedding_le_logHeight (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := weighted_posLog_le_logHeight (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have hlog : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have hMult : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end EmbeddingLogHeightBound

theorem embedding_log_height_bound : EmbeddingLogHeightBound := by
  intro L _ _ σ x
  rw [EmbeddingLogHeightBound.finrank_mul_ht_eq_log_height]
  exact EmbeddingLogHeightBound.log_norm_embedding_le_logHeight σ x

end ArithmeticCore.BinaryFormReduction
