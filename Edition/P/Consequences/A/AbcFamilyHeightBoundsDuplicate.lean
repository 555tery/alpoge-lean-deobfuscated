/- Reading edition
Repeats the derivation of naive height bounds for elliptic curves from a family of
abc-type inequalities, using the same rearrangement lemmas and nonnegativity of the
logarithmic discriminant.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module

private lemma delta_ratio_bounds {δ : ℝ} (hδ : 0 < δ) :
    0 < δ / (36 + 5 * δ) ∧ δ / (36 + 5 * δ) < 1 / 5 := by
  have hc : 0 < 36 + 5 * δ := by linarith
  refine ⟨div_pos hδ hc, ?_⟩
  rw [div_lt_div_iff₀ hc (by norm_num)]
  linarith

private lemma rearrange_bound_with_discr {δ X L A D : ℝ} (hδ : 0 < δ) (hD : 0 ≤ D)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * X ≤
      (1 + δ / (36 + 5 * δ)) * (L + 8) + A * (1 + D)) :
    X ≤ (6 + δ) * L + ((36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ)) * (1 + D) := by
  have hc : 0 < 36 + 5 * δ := by linarith
  have e1 : (1 - 5 * (δ / (36 + 5 * δ))) / 6 = 6 / (36 + 5 * δ) := by
    field_simp; ring
  have e2 : 1 + δ / (36 + 5 * δ) = (36 + 6 * δ) / (36 + 5 * δ) := by
    field_simp; ring
  rw [e1, e2] at h
  have h' : X ≤ (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
    have hk : 0 < (36 + 5 * δ) / 6 := by positivity
    have := mul_le_mul_of_nonneg_left h hk.le
    have l1 : (36 + 5 * δ) / 6 * (6 / (36 + 5 * δ) * X) = X := by field_simp
    have hProdEq : (36 + 5 * δ) / 6 * ((36 + 6 * δ) / (36 + 5 * δ) * (L + 8) + A * (1 + D)) =
        (6 + δ) * (L + 8) + (36 + 5 * δ) / 6 * (A * (1 + D)) := by
      field_simp; ring
    linarith
  have hA : A * (1 + D) ≤ max A 0 * (1 + D) :=
    mul_le_mul_of_nonneg_right (le_max_left A 0) (by linarith)
  have hA' : (36 + 5 * δ) / 6 * (A * (1 + D)) ≤ (36 + 5 * δ) / 6 * (max A 0 * (1 + D)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hEightLe : 8 * (6 + δ) ≤ 8 * (6 + δ) * (1 + D) := by nlinarith
  nlinarith

private lemma log_abs_discr_nonneg11 (F : Type) [Field F] [NumberField F] :
    0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem height_bounds_of_abc_family : UniformJointEstimatesImplyBounds := by
  intro hAssume
  have key : ∀ δ : ℝ, 0 < δ → ∀ d : ℕ, ∃ A : ℝ,
      ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ W : WeierstrassCurve F, W.Δ ≠ 0 →
        logMinDisc2 W ≤ (6 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|) ∧
        ht (jInv2 W) ≤ (6 + δ) * logTameCond2 W + A * (1 + log |(discr F : ℝ)|) := by
    intro δ hδ d
    obtain ⟨hε0, hEpsSmall⟩ := delta_ratio_bounds hδ
    obtain ⟨A, hA⟩ := hAssume _ hε0 hEpsSmall d
    refine ⟨(36 + 5 * δ) / 6 * max A 0 + 8 * (6 + δ) + log 1728, ?_⟩
    intro F _ _ hd W hW
    have hD := log_abs_discr_nonneg11 F
    have h := hA F hd W hW
    have hmax := rearrange_bound_with_discr hδ hD h
    have hLog1728Nonneg : 0 ≤ log (1728 : ℝ) := Real.log_nonneg (by norm_num)
    have hLogNonneg : 0 ≤ log 1728 * (1 + log |(discr F : ℝ)|) := by positivity
    have hM : logMinDisc2 W ≤ max (logMinDisc2 W) (ht (jInv2 W) - log 1728) := le_max_left _ _
    have hHtLeMax : ht (jInv2 W) - log 1728 ≤ max (logMinDisc2 W) (ht (jInv2 W) - log 1728) :=
      le_max_right _ _
    constructor <;> nlinarith
  exact ⟨fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).1,
    fun δ hδ d => (key δ hδ d).imp fun A hA F _ _ hd W hW => (hA F hd W hW).2⟩

end ArithmeticResults
