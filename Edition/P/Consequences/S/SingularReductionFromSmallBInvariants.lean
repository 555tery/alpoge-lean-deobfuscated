/- Reading edition
Shows that small p-adic norms of b4, b6 and b8 force the x-coordinate of a point with
singular reduction to have norm less than one.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem padic_norm_mul_lt_one_of_right {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private theorem padic_norm_mul_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private theorem padic_norm_add_lt_one {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem padic_norm_sub_lt_one {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact padic_norm_add_lt_one ha (by rwa [norm_neg])

private theorem norm_add_le_one {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem padic_norm_nat_cast_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

private theorem norm_x_lt_one_of_small_b_invariants (W : WeierstrassCurve ℚ_[p]) {x y : ℚ_[p]}
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (hB4 : ‖W.b₄‖ < 1)
    (hB6_2 : ‖W.b₆‖ < 1) (hbEight : ‖W.b₈‖ < 1) (heq : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1)
    (hA : ‖2 * y + W.a₁ * x + W.a₃‖ < 1)
    (hB : ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1) : ‖x‖ < 1 := by
  rw [Affine.equation_iff] at heq
  set A := 2 * y + W.a₁ * x + W.a₃
  set B := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  have hXSqBound : ‖2 * x‖ ≤ 1 := padic_norm_mul_le_one (by exact_mod_cast padic_norm_nat_cast_le_one 2) hx
  have hLogBound33 : ‖3 * x‖ ≤ 1 := padic_norm_mul_le_one (by exact_mod_cast padic_norm_nat_cast_le_one 3) hx
  have hAbsBound : ‖x ^ 2 * (W.b₂ + 4 * x)‖ < 1 := by
    have e : x ^ 2 * (W.b₂ + 4 * x) = A * A - 2 * x * W.b₄ - W.b₆ := by
      simp only [A, b₂, b₄, b₆]; linear_combination (-4) * heq
    rw [e]
    exact padic_norm_sub_lt_one (padic_norm_sub_lt_one (padic_norm_mul_lt_one_of_right hA.le hA)
        (padic_norm_mul_lt_one_of_right hXSqBound hB4))
      hB6_2
  have hLogLe : ‖x ^ 3 * (W.b₂ + 3 * x)‖ < 1 := by
    have e : x ^ 3 * (W.b₂ + 3 * x) = W.a₁ * A * B - B * B + (W.a₂ + 3 * x) * A * A - W.b₈ -
        3 * x * W.b₆ - 3 * x * x * W.b₄ := by
      simp only [A, B, b₂, b₄, b₆, b₈]
      linear_combination (-(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x)) * heq
    rw [e]
    have hBound1_2 := padic_norm_mul_le_one h₁ hA.le
    have hBound2_5 := padic_norm_mul_le_one (norm_add_le_one h₂ hLogBound33) hA.le
    exact padic_norm_sub_lt_one (padic_norm_sub_lt_one (padic_norm_sub_lt_one (padic_norm_add_lt_one
      (padic_norm_sub_lt_one (padic_norm_mul_lt_one_of_right hBound1_2 hB) (padic_norm_mul_lt_one_of_right hB.le hB))
      (padic_norm_mul_lt_one_of_right hBound2_5 hA)) hbEight) (padic_norm_mul_lt_one_of_right hLogBound33 hB6_2))
      (padic_norm_mul_lt_one_of_right (padic_norm_mul_le_one hLogBound33 hx) hB4)
  by_contra hlt
  have hx₁ : ‖x‖ = 1 := le_antisymm hx (not_lt.1 hlt)
  rw [norm_mul, norm_pow, hx₁, one_pow, one_mul] at hAbsBound hLogLe
  have hdiff : x = W.b₂ + 4 * x - (W.b₂ + 3 * x) := by ring
  exact hlt (hdiff ▸ padic_norm_sub_lt_one hAbsBound hLogLe)

theorem singular_reduction_norm_x_lt_one : MultiplicativeSingularXSmall := by
  intro p _ W x y hW heq ⟨hx, hA, hB⟩
  obtain ⟨-, h₄, h₆, h₈, -⟩ := hW
  have hcoe (z : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] z = z := PadicInt.algebraMap_apply z
  refine norm_x_lt_one_of_small_b_invariants _ ?_ ?_ ?_ ?_ ?_ heq hx ?_ ?_ <;>
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_b₄, map_b₆, map_b₈,
      hcoe, ← PadicInt.norm_def, PadicInt.norm_le_one, PadicInt.norm_lt_one_iff_dvd] at *
  exacts [h₈.trans h₄, h₈.trans h₆, h₈, hA, hB]

end ArithmeticResults
