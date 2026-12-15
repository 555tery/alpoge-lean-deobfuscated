/- Reading edition
Establishes a quadratic comparison inequality and bounds differences of Busemann slopes by
the norm of the direction times the distance between source points.
-/

module

public import P.Auxiliary.L.LocalEvaluationHeightLimits

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
variable {R : GrowthScale} {S : FinitePlace2 R}

theorem quadratic_comparison_of_linear_bound {n X m dist3 k : ℝ} (hk : 0 ≤ k) (h : (k + 1) * n ^ 2 - m - (k + 1) * dist3 * n ≤ X * n) :
    n ^ 2 - m - (m / (k + 1) + (k + 2) * dist3 * n) ≤ (X ^ 2 - k * (n * X)) / (k + 1) := by
  have pos : 0 < k + 1 := by linarith
  rw [le_div_iff₀ pos]
  have e : (n ^ 2 - m - (m / (k + 1) + (k + 2) * dist3 * n)) * (k + 1) =
      (k + 1) * n ^ 2 - (k + 2) * (m + (k + 1) * dist3 * n) := by
    field_simp
    ring
  have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k + 2)
  rw [e]
  nlinarith [sq_nonneg ((k + 1) * n - X)]

theorem busemannSlope_sub_le_norm_mul_dist {v : S.CATZeroModel} (h : v.BoxEstimates) (x z z' : S.X) :
    v.busemannSlope x (v.ν z) - v.busemannSlope x (v.ν z') ≤ norm2 x * dist z z' := by
  have zero : ∀ p, v.busemannSlope 0 p = 0 := fun p => by simpa [GramCone.zero_smul'] using h.busemann_smul_shift 0 x p
  have := h.abs_pairing_sub_le_of_volume_zero x 0 (v.ν z) (v.ν z')
  rw [zero, zero, sub_zero, sub_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_left (h.dist_le3 z z') dist_nonneg)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {z : σ → ℕ → ℝ} {α γ : σ} {w : σ × Fin R.n → ℝ≥0}

theorem exists_power_series_correction (hn : 0 < R.n) {𝔭 : Place2} (hNonzero : α ≠ γ) (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) (hWithinBounds3 : 𝔭.withinBounds R)
    (hw : InterlacingTails (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ levelProfile, R.BoxLaw (𝔭.tripleForm (Z α) (Z γ)) levelProfile)
    (k : ℕ) (a : ℝ≥0) :
    let z₀ := S.K Z w
    let dist3 := dist z₀ (S.truncate2 a z₀)
    let m := mass2 R.n S.κ (fun j => w (α, j)) - mass2 R.n S.κ fun j => w (γ, j)
    ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.tripleForm (Z α) (Z γ))) w) ≤ dist3 + √(2 * m / (k + 1)) ∧
      𝔭.depth R * (norm2 z₀ ^ 2 - m) + S.D x - S.D z₀ - 𝔭.depth R * (m / (k + 1) + (k + 3) * dist3 * norm2 z₀) ≤
        𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν z₀) := by
  intro z₀ dist3 m
  obtain ⟨F⟩ := S.exists_shearSupportWitness hDataZ hNonzero hz w (eventually_injective_int_cast k) a
  rw [sum_term_eq_triple_form] at hL ⊢
  obtain ⟨x, y, hy, e, lower, upper, controlled_approx_of_same_point⟩ :=
      S.coprime_combination_bound hn F hDataZ hNonzero k.succ_pos (eventually_injective_int_cast k) hw
      𝔭.convolveMatrix (den 𝔭)
    (numerator_denominator_bounds hWithinBounds3).1 (numerator_denominator_bounds hWithinBounds3).2
        (eventually_coprime_avoid_nodes hWithinBounds3 k) hL
  have pos : (0 : ℝ) < k + 1 := by positivity
  have depth := (tendsto_log_div_J hWithinBounds3).2
  have additionLawsExistIff := S.additionLawsExistIff hWithinBounds3
  refine ⟨((k + 1 : ℕ) : ℝ≥0)⁻¹ • x, by exact_mod_cast controlled_approx_of_same_point, ?_⟩
  push_cast at lower upper
  have main := div_le_div_of_nonneg_right (evaluation_height_le_slope F hWithinBounds3 hy e) pos.le
  have normalize_to_quadric := mul_le_mul_of_nonneg_left (quadratic_comparison_of_linear_bound k.cast_nonneg lower) depth
  have move : (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν (S.truncate2 a z₀)) / (k + 1) ≤
      (S.stageFactor 𝔭).busemannSlope x ((S.stageFactor 𝔭).ν z₀) / (k + 1) + dist3 * norm2 z₀ := by
    have profile_le_add_abs := busemannSlope_sub_le_norm_mul_dist additionLawsExistIff x (S.truncate2 a z₀) z₀
    rw [dist_comm] at profile_le_add_abs
    have := mul_le_mul_of_nonneg_right upper (dist_nonneg : 0 ≤ dist3)
    rw [div_add' _ _ _ pos.ne']
    exact div_le_div_of_nonneg_right (by linarith) pos.le
  have dim_column_span_move_eq := mul_le_mul_of_nonneg_left move depth
  have split : (𝔭.depth R * norm2 x ^ 2 - k * (𝔭.depth R * norm2 z₀ * norm2 x) + S.D x - (k + 1) * S.D z₀) / (k + 1) =
      𝔭.depth R * ((norm2 x ^ 2 - k * (norm2 z₀ * norm2 x)) / (k + 1)) + S.D x / (k + 1) - S.D z₀ := by
    field_simp
  rw [split, mul_div_assoc] at main
  rw [S.D_smul_translate, additionLawsExistIff.busemann_smul_shift]
  push_cast
  rw [inv_mul_eq_div, inv_mul_eq_div]
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.LocalHeightComparison
