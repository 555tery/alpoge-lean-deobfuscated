/- Reading edition
Proves that approximate moves compose with additive errors, controls displacement when
changing the base point, and derives prime power moves from the shear hypotheses.
-/

import P.ExplicitBounds.W.WeightedRepresentationEstimates
import P.ExplicitBounds.B.BoxLawShearPerturbation

open scoped NNReal
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

section
variable {A : ArithmeticModel} {q : Nat.Primes} {σ : Type} [Fintype σ] {Z : σ → ArithBounds.IntRandomVariable} {pt : A.X q}

theorem realizes_identity : realizesMove Z pt id 0 0 :=
  ⟨1, (by simp [ArithBounds.FamilyDisagreementBound, PrimeCoordinates.prob] : FamilyDisagreementBound Z Z 0), by simp⟩

theorem realizesMove.mono {φ : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : realizesMove Z pt φ p δ) (hp : p ≤ p') (hδ : δ ≤ δ') : realizesMove Z pt φ p' δ' :=
  let ⟨g, hg, hd⟩ := hφ
  ⟨g, hg.trans hp, hd.trans hδ⟩

theorem realizesMove.comp (hDataZ : ∀ α, Loc (Z α)) {φ φ' : (σ → ℤ) → σ → ℤ} {p δ p' δ' : ℝ}
    (hφ : realizesMove Z pt φ p δ) (hφ' : realizesMove Z pt φ' p' δ') :
    realizesMove Z pt (φ' ∘ φ) (p + p') (δ + δ') := by
  obtain ⟨g, hg, hd⟩ := hφ
  obtain ⟨g', hg', hd'⟩ := hφ'
  refine ⟨g * g', ?_, ?_⟩
  · have hloc : ∀ β, Loc (transformFrame φ' Z β) := fun β =>
      (PrimeCoordinates.Loc.stack hDataZ).comp fun v => φ' v β
    rw [rename_mul2, add_comm]
    exact coupled_trans _ _ _ _ _ (coupled_rename _ _ _ g (fun α => (hDataZ α).rename2 g') hloc hg')
      (coupled_map _ _ _ hg fun β v => φ' v β)
  · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
          rw [mul_smul]; exact dist_triangle _ _ _
      _ ≤ δ + δ' := by rw [_root_.dist_smul]; linarith

theorem realizesMove.absorb_shift {φ : (σ → ℤ) → σ → ℤ} {p δ : ℝ} (newPoint : A.X q)
    (hφ : realizesMove Z pt φ p δ) : realizesMove Z newPoint φ p (δ + 2 * dist pt newPoint) := by
  obtain ⟨g, hg, hd⟩ := hφ
  refine ⟨g, hg, ?_⟩
  calc dist (g • newPoint) newPoint ≤ dist (g • newPoint) (g • pt) + dist (g • pt) pt + dist pt newPoint :=
        dist_triangle4 _ _ _ _
    _ ≤ δ + 2 * dist pt newPoint := by rw [_root_.dist_smul, dist_comm newPoint]; linarith

end

section
variable {A : ArithmeticModel}

private theorem dist_nu_nat_smul_le (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.pl q).nu2 ((m : ℝ≥0) • x)) ((A.pl q).nu2 ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.pl q).center_properties _ _).1.trans ?_
  rw [Filtration2.truncation_smul, Filtration2.truncation_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_truncation_le (A.pl q).mass_eq_one x y) (Nat.cast_nonneg m)

private theorem dist_inv_smul_le_four_mul {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) :
    dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hk' : (k : ℝ≥0) ≠ 0 := by positivity
  have hOneLeK5 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hOneLeK5 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

end

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}

theorem ScaleHypotheses2.realizes_prime_power_shear (h : K.ScaleHypotheses2) {σ : Type} [Fintype σ]
    [DecidableEq σ] {Z : σ → ArithBounds.IntRandomVariable} {z : σ → ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F}
    (hc : K.ShearConditions Z z α γ a y) :
    K.level.PrimeBlockPartition K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.scaleSq ≤ z α →
      m * Real.log (q : ℕ) ≤ K.J → realizesMove (A := A) (q := q) Z
        ((A.pl q).nu2 ((m : ℝ≥0) • y)) (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.levelLambdaDivPow 59) := by
  have hb := h.numerical_bounds
  obtain ⟨f, hf, B, hB, hStepDistLe⟩ := h.params_step_approx_spec Z z α γ a y hc
  refine ⟨B, hB, fun q hqW hQLe m hGapLe hBound => ?_⟩
  have hStepDistLe := hStepDistLe q hqW hQLe m
  have hq : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt
  have hPowCastEqExp : (((q : ℕ) ^ m : ℕ) : ℝ) = Real.exp (m * Real.log (q : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith), Nat.cast_pow]
  set u : ℕ := (q : ℕ) ^ m with hu
  have hExpErrorLe : 2 * |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ K.π / (K.Q : ℝ) ^ 20 := by
    have h1 : |((u : ℤ) : ℝ)| * Real.exp (z γ - z α) ≤ Real.exp (-K.scaleSq) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hPowCastEqExp, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-K.scaleSq) ≤ K.π / (K.Q : ℝ) ^ 60 := by
      rw [le_div_iff₀ (hb.q_pow_pos 60), mul_comm]
      exact hb.pi_lower_bounds.2.1
    have h3 := hb.hundred_mul_div_q_pow_le hb.pi_lower_bounds.1.le (show 20 < 60 by norm_num)
    have h4 : 0 ≤ K.π / (K.Q : ℝ) ^ 60 := div_nonneg hb.pi_lower_bounds.1.le (hb.q_pow_pos 60).le
    rw [mul_assoc]
    linarith
  obtain ⟨g, hg⟩ := exists_renaming_coupling_of_box_laws Z (updateLinearCombination Z α γ 1 (u : ℤ))
    z 0 _ hc.hCoordFamily
    (box_law_row_op Z z 0 hc.hCoordFamily α γ hc.ne (u : ℤ))
  have hDisagreementLeScaled : ArithBounds.FamilyDisagreementBound (renameFamily g Z) (updateLinearCombination Z α γ 1
      (u : ℤ)) (K.π / (K.Q : ℝ) ^ 20) :=
    le_trans hg (by linarith)
  have hDisagreementLePi : ArithBounds.FamilyDisagreementBound (renameFamily g Z) (updateLinearCombination Z α γ 1 (u : ℤ)) K.π :=
    le_trans hDisagreementLeScaled (div_le_self hb.pi_lower_bounds.1.le (hb.one_le_q_pow_real 20))
  have happ : transformFrame (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) Z =
      updateLinearCombination Z α γ 1 (u : ℤ) := by
    funext β ω
    by_cases hβ : β = α
    · subst hβ
      simp [transformFrame, updateLinearCombination, hu]
    · simp [transformFrame, updateLinearCombination, hβ]
  refine ⟨g, happ ▸ hDisagreementLeScaled, ?_⟩
  have hOneLeK5 : 1 ≤ K.k := le_trans (by norm_num) hb.nodes.1
  have he1 : 1 ≤ K.levelLambdaDivPow 60 := hb.one_le_scaled_lambda le_rfl
  have hUpdateEstimate := frame_conditions_of_size_bounds hb (Z' := updateLinearCombination Z α γ 1 (u :
      ℤ)) g hc.hCoordFamily hc.hundred_le_lam hc.card
  have hcc : 1 + 2 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (hb.hundred_mul_q_pow_le_nat (show 0 < 59 by norm_num))
  have hy := representsWeights.scale_by_k_of_small hb hc.hCardBound4 hc.rep
  have hUpdateZero : updateLinearCombination Z α γ 1 ((0 : ℕ) : ℤ) = Z := by simp [updateLinearCombination]
  have h0 := hf 0 (by simpa using (Real.exp_pos K.J).le)
  rw [hUpdateZero] at h0
  have d0 := representsWeights.distance_gram_and_norm_bounds hb hUpdateEstimate.2.1 hy h0 (by norm_num) (by norm_num) hcc
  have hDistLeHeightError : dist y ((K.k : ℝ≥0)⁻¹ • f 0) ≤ 4 * K.levelLambdaDivPow 60 :=
    dist_inv_smul_le_four_mul hOneLeK5 he1 ((le_abs_self _).trans (by simpa [d0.2.2.2.2] using d0.1))
  have hgy : K.representsWeights (updateLinearCombination Z α γ 1 (u : ℤ)) ((K.k : ℝ≥0) • a) (g • ((K.k : ℝ≥0) • y))
      (K.k * K.levelLambdaDivPow 60) 99 1 :=
    representsWeights.change_frame hb hDisagreementLePi (representsWeights.smul hb g hc.hCoordFamily.1 hy)
  have hU := hf u (by rw [hPowCastEqExp]; exact Real.exp_le_exp.2 hBound)
  have d1 := representsWeights.distance_gram_and_norm_bounds hb (hUpdateEstimate.2.2 hDisagreementLePi) hgy hU
      (by norm_num) (by norm_num) hcc
  have hcomm : g • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g • y) := A.actOn_smul g _ y
  have A1 : dist (g • y) ((K.k : ℝ≥0)⁻¹ • f u) ≤ 4 * K.levelLambdaDivPow 60 :=
    dist_inv_smul_le_four_mul hOneLeK5 he1 (hcomm ▸ (le_abs_self _).trans (by simpa [d1.2.2.2.2] using d1.1))
  have hSmulNu : g • (A.pl q).nu2 ((m : ℝ≥0) • y) = (A.pl q).nu2 ((m : ℝ≥0) • (g • y)) := by
    rw [← (A.placeData_actOn q g ((m : ℝ≥0) • y) 0 ((A.pl q).nu2 0)).1]
    exact congrArg _ (A.actOn_smul g _ y)
  have e1 := (dist_nu_nat_smul_le q m (g • y) ((K.k : ℝ≥0)⁻¹ • f u)).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have hDistEstimate := (dist_nu_nat_smul_le q m y ((K.k : ℝ≥0)⁻¹ • f 0)).trans
    (mul_le_mul_of_nonneg_left hDistLeHeightError (Nat.cast_nonneg m))
  rw [dist_comm] at hDistEstimate hStepDistLe
  have hScaledErrorLe := mul_le_mul_of_nonneg_left (hb.hundred_mul_scaled_lambda_le (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hMulErrorNonneg : 0 ≤ (m : ℝ) * K.levelLambdaDivPow 60 :=
    mul_nonneg (Nat.cast_nonneg m) (hb.scaled_lambda_pos 60).le
  rw [hSmulNu]
  calc _ ≤ _ := dist_triangle4 _ ((A.pl q).nu2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f u))
        ((A.pl q).nu2 ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • f 0)) _
    _ ≤ m * (4 * K.levelLambdaDivPow 60) + m * K.levelLambdaDivPow 60 + m * (4 * K.levelLambdaDivPow 60) := by gcongr
    _ ≤ m * K.levelLambdaDivPow 59 := by linarith

end ScaleParameters

end ArithBounds.InfiniteDepthScaling
