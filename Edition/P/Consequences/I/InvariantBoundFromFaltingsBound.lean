/- Reading edition
Combines a Faltings height bound with discriminant estimates, positivity of the weighted
radical and a logarithmic inequality to bound the size of Weierstrass invariants.
-/

module
public import P.Consequences.E.EllipticPeriodsAndHeightConductorBounds

@[expose] public section

namespace ArithmeticResults

open Real

private lemma weightedRadical_pos (x k : ℤ) : 0 < weightedRadical x k := by
  unfold weightedRadical
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma abs_disc_le_max_invariants (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have hC6Sq := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have rho_inv_mul_rho := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma invariantSize_complex_of_int (W : WeierstrassCurve ℤ) :
    invariantSize (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [invariantSize, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma norm_complex_disc_of_int (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma log_one_add_le_mul_sub_log {δ s : ℝ} (hDeltaPos18 : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ hDeltaPos18]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' hDeltaPos18.ne', log_exp]

theorem invariant_bound_of_faltings_bound : InvariantBoundOfFaltingsBound := by
  intro hLowBound hUp hDeltaPos2 δ' hDeltaPos
  obtain ⟨C0, hC0Bound⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have hDeltaPos18 : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, hC1Bound⟩ := hDeltaPos2 δ hDeltaPos18
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ hWHyp => ?_⟩
  have hM := abs_disc_le_max_invariants W
  have hDiscAbsGeOne : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have hInvSize := invariantSize_complex_of_int W
  have hNormDisc := norm_complex_disc_of_int W
  set complexCurve := W.map (Int.castRingHom ℂ)
  set S := invariantSize complexCurve
  have hS1 : 1 ≤ S := by rw [hInvSize]; exact_mod_cast hDiscAbsGeOne.trans hM
  have hS0 : 0 < S := by linarith
  have hDeltaNormLower : 1 ≤ ‖complexCurve.Δ‖ := by rw [hNormDisc]; exact_mod_cast hDiscAbsGeOne
  have hDeltaNormUpper : ‖complexCurve.Δ‖ ≤ S := by rw [hNormDisc, hInvSize]; exact_mod_cast hM
  have hComplexDelta : complexCurve.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDeltaNormLower
    linarith
  set A := importedCurveArea complexCurve
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have hAPos : 0 < A := lt_of_lt_of_le hp (hLowBound complexCurve hComplexDelta)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have hqLower : 1 ≤ S / ‖complexCurve.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have hqPos2 : 0 ≤ log (S / ‖complexCurve.Δ‖) := log_nonneg hqLower
  have hqs : log (S / ‖complexCurve.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le hDeltaNormLower)
  have hAUpper : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖complexCurve.Δ‖)) := hC0Bound complexCurve hComplexDelta
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖complexCurve.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hLogAUpper : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log hAPos hAUpper
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have hAuxBound := log_one_add_le_mul_sub_log hDeltaPos18 (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ curveWeightedRadical W := by exact_mod_cast weightedRadical_pos W.c₄ W.Δ
  have hN : 0 < (curveWeightedRadical W : ℝ) := by linarith
  set n := log (curveWeightedRadical W : ℝ) with hn
  have hNNonneg : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := hC1Bound W hΔ hWHyp
  have hSBound : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have hKLeAbs := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg hNNonneg (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg hDeltaPos18.le hNNonneg) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← hInvSize, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end ArithmeticResults
