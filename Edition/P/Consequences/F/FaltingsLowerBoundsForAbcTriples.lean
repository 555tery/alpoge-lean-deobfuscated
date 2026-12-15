/- Reading edition
Uses complex area estimates to bound integral Faltings height from below and relates the
invariant size to the largest entry of an abc triple.
-/

module
public import P.Consequences.F.FaltingsToNaturalInequalityDefinitions

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private theorem abs_discr_le_invariant_max (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have hCubeLe18 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have rho_inv_mul_rho := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private theorem invariant_size_map_int_cast (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private theorem norm_complex_discr_eq_int_abs (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private theorem log_one_add_le_affine {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    log (1 + t) ≤ ε * (1 + t) - 1 - log ε := by
  have h := log_le_sub_one_of_pos (mul_pos hε (by linarith : (0 : ℝ) < 1 + t))
  rw [log_mul hε.ne' (by linarith)] at h
  linarith

private theorem log_size_and_faltings_lower_bound (hPeriodLower2 : ComplexPeriodLowerBound) (C₀ : ℝ)
    (hC₀ : ∀ W : WeierstrassCurve ℂ, W.Δ ≠ 0 →
      importedCurveArea W ≤ C₀ * invariantSize W ^ (-(1 / 6 : ℝ)) * (1 + log (invariantSize W / ‖W.Δ‖)))
    (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) ∧
      log (invariantSize (W.map (Int.castRingHom ℂ))) / 12 - 1 / 2 * log C₀ -
          1 / 2 * log (1 + log (invariantSize (W.map (Int.castRingHom ℂ)))) ≤
        importedFaltingsHeightInt W := by
  have hM := abs_discr_le_invariant_max W
  have hDeltaOne : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have hSizeMap := invariant_size_map_int_cast W
  have hDeltaEq10 := norm_complex_discr_eq_int_abs W
  unfold importedFaltingsHeightInt
  set ComplexDegreeBound := W.map (Int.castRingHom ℂ) with hCharAux3
  set S := invariantSize ComplexDegreeBound with hS
  have hS1 : 1 ≤ S := by rw [hSizeMap]; exact_mod_cast hDeltaOne.trans hM
  have hS0 : 0 < S := by linarith
  have hDeltaNormLower : 1 ≤ ‖ComplexDegreeBound.Δ‖ := by rw [hDeltaEq10]; exact_mod_cast hDeltaOne
  have hDeltaNormUpper : ‖ComplexDegreeBound.Δ‖ ≤ S := by rw [hDeltaEq10, hSizeMap]; exact_mod_cast hM
  have hComplexDelta : ComplexDegreeBound.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDeltaNormLower
    linarith
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have hNonneg : 0 < importedCurveArea ComplexDegreeBound := lt_of_lt_of_le hp (hPeriodLower2 ComplexDegreeBound hComplexDelta)
  have hs0 : 0 ≤ log S := log_nonneg hS1
  have hqLower : 1 ≤ S / ‖ComplexDegreeBound.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hqPos2 : 0 ≤ log (S / ‖ComplexDegreeBound.Δ‖) := log_nonneg hqLower
  have hqs : log (S / ‖ComplexDegreeBound.Δ‖) ≤ log S := log_le_log (by linarith) (div_le_self hS0.le hDeltaNormLower)
  have hAAux2 := hC₀ ComplexDegreeBound hComplexDelta
  have hCNonneg : 0 < C₀ := by
    by_contra hlt
    have hneg : C₀ ≤ 0 := not_lt.mp hlt
    have : C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖ComplexDegreeBound.Δ‖)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg hp.le) (by linarith)
    linarith
  have hLogA : log (importedCurveArea ComplexDegreeBound) ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
    calc log (importedCurveArea ComplexDegreeBound) ≤ log (C₀ * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖ComplexDegreeBound.Δ‖))) :=
          log_le_log hNonneg hAAux2
      _ = log C₀ + -(1 / 6) * log S + log (1 + log (S / ‖ComplexDegreeBound.Δ‖)) := by
          rw [log_mul (mul_pos hCNonneg hp).ne' (by linarith), log_mul hCNonneg.ne' hp.ne',
            log_rpow hS0]
      _ ≤ log C₀ + -(1 / 6) * log S + log (1 + log S) := by
          have := log_le_log (by linarith) (by linarith : 1 + log (S / ‖ComplexDegreeBound.Δ‖) ≤ 1 + log S)
          linarith
  exact ⟨hs0, by linarith⟩

private theorem six_log_le_log_size_add_log_eight (W : WeierstrassCurve ℤ) (c : ℕ) (hc : 0 < c)
    (hcSqLe : (c : ℤ) ^ 2 ≤ 2 * |W.c₄|) :
    6 * log c - log 8 ≤ log (invariantSize (W.map (Int.castRingHom ℂ))) := by
  have hSizeMap := invariant_size_map_int_cast W
  have hcR : ((c : ℝ)) ^ 2 ≤ 2 * |(W.c₄ : ℝ)| := by exact_mod_cast hcSqLe
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hCubeLe18 : ((c : ℝ) ^ 2) ^ 3 ≤ (2 * |(W.c₄ : ℝ)|) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hcR 3
  have hm : |(W.c₄ : ℝ)| ^ 3 ≤ invariantSize (W.map (Int.castRingHom ℂ)) := by
    rw [hSizeMap]
    have := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
    exact_mod_cast this
  have hle : (c : ℝ) ^ 6 ≤ 8 * invariantSize (W.map (Int.castRingHom ℂ)) := by
    have : ((c : ℝ) ^ 2) ^ 3 = (c : ℝ) ^ 6 := by ring
    have h2 : (2 * |(W.c₄ : ℝ)|) ^ 3 = 8 * |(W.c₄ : ℝ)| ^ 3 := by ring
    linarith
  have hS0 : 0 < invariantSize (W.map (Int.castRingHom ℂ)) := by
    have : 0 < (c : ℝ) ^ 6 := by positivity
    linarith
  have := log_le_log (by positivity) hle
  rw [log_pow, log_mul (by norm_num) hS0.ne'] at this
  push_cast at this
  linarith

theorem abc_of_faltings_and_area_bounds : MinimalCurveBoundOfPeriodBounds := by
  intro exists_comparison_model hPeriodLower2 hUp η hη a b c ha hb hab habc
  set ε : ℝ := η / (6 * (2 + η)) with hε
  have hε0 : 0 < ε := by positivity
  set K : ℝ := 1 / 2 * log (1152 * π) + ε / 2 - 1 / 2 - 1 / 2 * log ε with hK
  obtain ⟨W, hΔ, hMin2, -, hcSqLe, hCompare⟩ := exists_comparison_model a b c ha hb hab habc
  refine ⟨W, hΔ, hMin2, hCompare, ?_⟩
  obtain ⟨hs0, hh⟩ := log_size_and_faltings_lower_bound hPeriodLower2 (1152 * π) hUp W hΔ
  have hc : 0 < c := by omega
  have hSRel := six_log_le_log_size_add_log_eight W c hc hcSqLe
  set t := log (invariantSize (W.map (Int.castRingHom ℂ))) with ht
  have hl := log_one_add_le_affine hε0 hs0
  have hk : (2 + η) * (1 / 12 - ε / 2) = 1 / 6 := by
    rw [hε]
    field_simp
    ring
  have hLin2 : (1 / 12 - ε / 2) * t - K ≤ importedFaltingsHeightInt W := by
    rw [hK]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hLin2 (by linarith : (0 : ℝ) ≤ 2 + η)
  have heq : (2 + η) * ((1 / 12 - ε / 2) * t - K) = t / 6 - (2 + η) * K := by
    rw [mul_sub, ← mul_assoc, hk]
    ring
  rw [heq] at hmul
  linarith

end ArithmeticResults
