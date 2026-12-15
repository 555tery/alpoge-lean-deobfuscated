/- Reading edition
Uses a one-sided radius condition at center zero to compare scaled directional orders with
logarithmic derivatives when the chart parameter is nonzero.
-/

import P.Arithmetic.R.RadiusTransitionsForGaussValuations
import P.Arithmetic.G.GaussianRayGermsAndLogDerivativeBounds

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open ArithmeticCore.ValuationComplexes Classical
namespace RadiusTransitions

section FiltrationGeometry3
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : SquareStepRayCover l D} {j : A.I}
  {a ρ : PadicAlgCl p} {o : Bool} {w : Valuation F Γ}
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

theorem AdmissibleRadiusDirection.exists_nearby_admissible_radius {c : K} (h : AdmissibleRadiusDirection c a ρ o)
    {x y : ℝ} (hx : x < ‖ρ‖) (hy : ‖ρ‖ < y) : ∃ r > 0, x ≤ r ∧ r ≤ y ∧
    (if o then ‖ρ‖ < r else r < ‖ρ‖) ∧ ∀ τ : K, min r ‖ρ‖ < ‖τ‖ → ‖τ‖ < max r ‖ρ‖ → AdmissibleRadius c a τ ∧
      if o then ‖ρ‖ < ‖τ‖ ∧ ‖τ‖ < y else x < ‖τ‖ ∧ ‖τ‖ < ‖ρ‖ := by
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have d := h.2.2
  cases o
  · rw [if_neg Bool.false_ne_true] at d
    have hc : (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) < ‖ρ‖ := by
      split_ifs with h'
      exacts [half_lt_self p0, max_lt ((lt_max_iff.1 d.2).resolve_left h') (half_lt_self p0)]
    have h0 : 0 < (if ‖c‖ < ‖a‖ then ‖ρ‖ / 2 else max ‖c‖ (‖ρ‖ / 2)) := by
      split_ifs
      exacts [half_pos p0, lt_max_of_lt_right (half_pos p0)]
    have hm := max_lt hx hc
    refine ⟨_, lt_max_of_lt_right h0, le_max_left x _, (hm.trans hy).le, hm, fun τ t t' => ?_⟩
    rw [min_eq_left hm.le, max_lt_iff] at t
    rw [max_eq_right hm.le] at t'
    refine ⟨⟨h.1, norm_pos_iff.1 (h0.trans t.2), t'.trans_le d.1, ?_⟩, t.1, t'⟩
    have := t.2
    split_ifs at this with h'
    exacts [lt_max_of_lt_left h', lt_max_of_lt_right ((le_max_left _ _).trans_lt this)]
  · rw [if_pos rfl] at d
    have hm := lt_min hy d.1
    refine ⟨_, p0.trans hm, (hx.trans hm).le, min_le_left _ _, hm, fun τ t t' => ?_⟩
    rw [min_eq_right hm.le] at t
    rw [max_eq_left hm.le, lt_min_iff] at t'
    exact ⟨h.admissible_of_larger_radius t t'.2, t, t'.1⟩

variable (A j) in
theorem rat_restricts_of_zero_center (hc : A.c j ≠ 0) (h : AdmissibleRadius (A.c j) 0 ρ) (S :
    DirectionalValuationSystem p K F D) (d : S.Dir)
    (h0 : S.projectedUnitValuation = (A.H j).v 0 ρ) (hw : IsDirectionalGermValuation A j 0 ρ o (S.w d)) :
        IsLogDerivativeCompatible S d := by
  obtain ⟨hKappa, hKappaPos, hst⟩ := A.one4 j
  simp only [if_neg hc] at hst
  have p0 : 0 < ‖ρ‖ := norm_pos_iff.2 h.2.1
  have hd : AdmissibleRadiusDirection (A.c j) 0 ρ o := ⟨h.1, h.2.1, by
    split_ifs
    exacts [⟨h.2.2.1, h.2.2.2.le⟩, ⟨h.2.2.1.le, h.2.2.2⟩]⟩
  have hconst : ∀ t : K, t ≠ 0 → size2 (S.w d (ι t)) = Real.log ‖t‖ := fun t _ => by rw [S.size, h0, (A.H j).norm]
  have hbound : ∀ g : F, g ≠ 0 → ∀ τ : K, ‖((secondaryOrder (S.w d g) : ℤ) : K)‖ ≠ ‖τ‖ → D g / g - ι (hKappa * τ) ≠ 0 ∧
      Real.log (‖hKappa‖ * max ‖((secondaryOrder (S.w d g) : ℤ) : K)‖ ‖τ‖) ≤ size2 (S.w d (D g / g - ι (hKappa * τ))) := by
    intro g hg τ hτ
    obtain ⟨P, Q, hs, -⟩ := (A.H j).split g hg
    obtain ⟨n1, hFirstBound4⟩ := rat_restricts_of_param_ne_zero.aeval_ne_zero_of_ratio_approx _ _ g P Q (hs 0 ρ h)
    obtain ⟨ε, e, -, k1_2, k2, a1, a2⟩ := rat_restricts_of_param_ne_zero.exists_dominant_indices_both_sides P (fun e =>
        n1 (by simp [e])) _ p0
    obtain ⟨ε', e', -, k1', hSizeLower2, b1, b2⟩ := rat_restricts_of_param_ne_zero.exists_dominant_indices_both_sides Q
        (fun e => hFirstBound4 (by simp [e])) _ p0
    have m0 := lt_min e e'
    obtain ⟨k, k', dom⟩ : ∃ k k', ∀ t : ℝ, (if o then ‖ρ‖ < t ∧ t < ‖ρ‖ + min ε ε' else ‖ρ‖ - min ε ε' < t ∧ t < ‖ρ‖) →
        rat_restricts_of_param_ne_zero.IsStrictlyDominant P t k ∧ rat_restricts_of_param_ne_zero.IsStrictlyDominant Q t k' := by
      have l1 := min_le_left ε ε'
      have routing_lower_bound := min_le_right ε ε'
      cases o
      · exact ⟨k2, hSizeLower2, fun t ⟨t1, t2⟩ => ⟨a2 t (by linarith) t2, b2 t (by linarith) t2⟩⟩
      · exact ⟨k1_2, k1', fun t ⟨t1, t2⟩ => ⟨a1 t t1 (by linarith), b1 t t1 (by linarith)⟩⟩
    obtain ⟨r, hrZeroCond, -, -, r1, r2⟩ := hd.exists_nearby_admissible_radius (sub_lt_self _ m0) (lt_add_of_pos_right _ m0)
    have e1 := (hw.dim_and_order_of_affine_log_norm h.2.1 hg (n := (k : ℤ) - k') hrZeroCond r1 fun σ t1 t2 => ⟨(r2 σ t1 t2).1,
      (rat_restricts_of_param_ne_zero.ray_dim_of_ratio_approx (A.H j).toHypotheses2 σ (r2 σ t1 t2).1 g P Q (hs 0 σ (r2 σ t1 t2).1) k k'
        (dom _ (r2 σ t1 t2).2).1 (dom _ (r2 σ t1 t2).2).2).trans (by push_cast; rfl)⟩).2
    have hn : ‖((secondaryOrder (S.w d g) : ℤ) : K)‖ = ‖(((k : ℤ) - k' : ℤ) : K)‖ := by
      rw [e1]
      split_ifs
      exacts [by rw [Int.cast_neg, norm_neg], rfl]
    rw [hn] at hτ ⊢
    have ev : EventuallyAlongRadius (A.c j) 0 ρ o fun σ => D g / g - ι (hKappa * τ) ≠ 0 ∧
        Real.log (‖hKappa‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) ≤ size2 ((A.H j).v 0 σ (D g / g - ι (hKappa * τ))) := by
      refine ⟨|Real.log r - Real.log ‖ρ‖|, abs_pos.2 (sub_ne_zero.2 fun e => ?_), fun σ s t1 t2 => ?_⟩
      · rw [Real.log_injOn_pos hrZeroCond p0 e] at r1
        simp at r1
      have s0 : 0 < ‖σ‖ := norm_pos_iff.2 s.2.1
      have : min r ‖ρ‖ < ‖σ‖ ∧ ‖σ‖ < max r ‖ρ‖ := by
        cases o
        · rw [abs_of_neg (sub_neg.2 (Real.log_lt_log hrZeroCond r1)), abs_lt] at t2
          exact ⟨min_lt_of_left_lt ((Real.log_lt_log_iff hrZeroCond s0).1 (by linarith [t2.1])), lt_max_of_lt_right t1⟩
        · rw [abs_of_pos (sub_pos.2 (Real.log_lt_log p0 r1)), abs_lt] at t2
          exact ⟨min_lt_of_right_lt t1, lt_max_of_lt_left ((Real.log_lt_log_iff s0 hrZeroCond).1 (by linarith [t2.2]))⟩
      have complexDimension2 := dom _ (r2 σ this.1 this.2).2
      exact rat_restricts_of_param_ne_zero.log_deriv_dim_lower_of_norm_ne (A.H j).toHypotheses2 hKappa hKappaPos
          hst σ s g hg P Q (hs 0 σ s) k k' complexDimension2.1 complexDimension2.2 τ hτ
    obtain ⟨-, -, -, x0, -⟩ := ev.exists_admissible_of_eventually_within h
    refine ⟨x0, not_lt.1 fun hlt => ?_⟩
    generalize D g / g - ι (hKappa * τ) = x at *
    generalize Real.log (‖hKappa‖ * max ‖(((k : ℤ) - k' : ℤ) : K)‖ ‖τ‖) = L at *
    have scaleChain : EventuallyAlongRadius (A.c j) 0 ρ o fun σ =>
        |Real.log ‖σ‖ - Real.log ‖ρ‖| < (L - size2 (S.w d x)) / (|(secondaryOrder (S.w d x) : ℝ)| + 1) :=
      ⟨_, by have := sub_pos.2 hlt; positivity, fun _ _ _ t => t⟩
    obtain ⟨σ, -, t, ⟨c1, c2⟩, finiteness_branch_of_auxiliary_results⟩ :=
        ((ev.eventually_within_and scaleChain).eventually_within_and (hw x x0)).exists_admissible_of_eventually_within h
    have slotLabels := (lt_div_iff₀ (by positivity)).1 c2
    have widthFactor := c1.2
    rw [finiteness_branch_of_auxiliary_results] at widthFactor
    nlinarith [neg_abs_le (secondaryOrder (S.w d x) : ℝ)]
  refine ⟨hKappa, hKappaPos, fun g hg => ⟨?_, ?_⟩⟩
  · by_cases hm : secondaryOrder (S.w d g) = 0
    · rw [hm]
      simp
    have hmAux2 : ((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := Int.cast_ne_zero.2 hm
    have h0 : ‖((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p)‖ ≠ ‖(0 : PadicAlgCl p)‖ := by
      rw [norm_zero]
      exact norm_ne_zero_iff.2 hmAux2
    obtain ⟨hNonzero, hle⟩ := hbound g hg 0 h0
    simp only [mul_zero, map_zero, sub_zero, norm_zero] at hNonzero hle
    have e1 : ((secondaryOrder (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F hKappa =
        algebraMap (PadicAlgCl p) F (((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa) := by
      rw [map_mul, map_intCast]
    have hAuxBound6 : ((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa ≠ 0 := mul_ne_zero hmAux2 hKappaPos
    rw [e1, rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le S d
      ((_root_.map_ne_zero (algebraMap (PadicAlgCl p) F)).2 hAuxBound6) hNonzero, hconst _ hAuxBound6, norm_mul]
    rw [max_eq_left (norm_nonneg _)] at hle
    rwa [mul_comm]
  · intro κ hκ
    have hκ' : κ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.map_zero] at hκ
      exact absurd hκ (not_lt.2 zero_le)
    have hMapKappaNeZero : algebraMap (PadicAlgCl p) F κ ≠ 0 := (_root_.map_ne_zero _).2 hκ'
    have hOrderNorm : ‖((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p)‖ = ‖κ / hKappa‖ := by
      by_contra hNonzero
      obtain ⟨hx, hle⟩ := hbound g hg (κ / hKappa) hNonzero
      rw [mul_div_cancel₀ _ hKappaPos] at hx hle
      have hle' : S.projectedUnitValuation (algebraMap (PadicAlgCl p) F κ) ≤
          S.projectedUnitValuation (D g / g - algebraMap (PadicAlgCl p) F κ) := by
        rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le S d hMapKappaNeZero hx, hconst κ hκ']
        refine le_trans ?_ hle
        apply Real.log_le_log (norm_pos_iff.2 hκ')
        have h2 : ‖κ‖ = ‖hKappa‖ * ‖κ / hKappa‖ := by
          rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hKappaPos)]
        rw [h2]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      exact absurd hκ (not_lt.2 hle')
    have hmAux2 : ((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) ≠ 0 := by
      intro h
      rw [h, norm_zero, eq_comm, norm_eq_zero] at hOrderNorm
      exact div_ne_zero hκ' hKappaPos hOrderNorm
    have hAuxBound6 : ((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa ≠ 0 := mul_ne_zero hmAux2 hKappaPos
    have hnorm : ‖((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa‖ = ‖κ‖ := by
      rw [norm_mul, hOrderNorm, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hKappaPos)]
    have e1 : ((secondaryOrder (S.w d g) : ℤ) : F) * algebraMap (PadicAlgCl p) F hKappa =
        algebraMap (PadicAlgCl p) F (((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa) := by
      rw [map_mul, map_intCast]
    have hm0 : algebraMap (PadicAlgCl p) F (((secondaryOrder (S.w d g) : ℤ) : PadicAlgCl p) * hKappa)
        ≠ 0 := (_root_.map_ne_zero _).2 hAuxBound6
    rw [e1]
    apply le_antisymm
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le S d hm0 hMapKappaNeZero, hconst _ hAuxBound6, hconst _ hκ', hnorm]
    · rw [rat_restricts_of_param_ne_zero.base_indicator_le_iff_dim_le S d hMapKappaNeZero hm0, hconst _ hAuxBound6, hconst _ hκ', hnorm]
end FiltrationGeometry3

end RadiusTransitions

end ArithmeticCore.PadicCubicGrowth
