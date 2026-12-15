/- Reading edition
Bounds the absolute change in logarithmic height under a rational affine transformation
with nonzero slope by a constant depending only on its coefficients.
-/

module
public import P.Consequences.C.CanonicalHeightBoundViaShortModels

public section

namespace ArithmeticResults

open Height Real

private lemma log_height_affine_le (a b x : ℚ) :
    logHeight₁ (a * x + b) ≤
      logHeight₁ x + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have h₁ := logHeight₁_add_le (a * x) b
  have h₂ := logHeight₁_mul_le a x
  linarith

private lemma log_height_le_affine {a : ℚ} (ha : a ≠ 0) (b x : ℚ) :
    logHeight₁ x ≤
      logHeight₁ (a * x + b) + (totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b) := by
  have hx : x = a⁻¹ * ((a * x + b) - b) := by field_simp; ring
  have h₁ := logHeight₁_mul_le a⁻¹ ((a * x + b) - b)
  have h₂ := logHeight₁_sub_le (a * x + b) b
  rw [logHeight₁_inv, ← hx] at h₁
  linarith

theorem affine_log_height_difference_bounded : AffineLogHeightDifferenceBound := by
  intro a b ha
  refine ⟨totalWeight ℚ * log 2 + logHeight₁ a + logHeight₁ b, fun x ↦ ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [log_height_affine_le a b x]
  · linarith [log_height_le_affine ha b x]

end ArithmeticResults
