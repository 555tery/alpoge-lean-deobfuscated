/- Reading edition
Characterizes scaled logarithms of positive sup ratios as log-ratio definable functions,
and proves auxiliary identities for logarithms of maxima, infima and the truncation
max(x,1)/max(x⁻¹,1).
-/

import P.Vojta.H.HeightGapIntegralityCertificates
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace LogRatioDefinability
variable {P : Type} [HasSize P] {V : P → Type}

theorem iSup_abs_pos_of_ne_zero3 {K k : Type} [Finite K] [Field k] (v : AbsoluteValue k ℝ) (T : K → k) (h : T ≠ 0) :
    0 < ⨆ j, v (T j) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact lt_of_lt_of_le (v.pos_iff.2 hj) (le_ciSup (Set.finite_range fun j => v (T j)).bddAbove j)

theorem logRatio_congr {f g : ∀ π, ValuedPoint (V π) → ℝ} (h : IsLogRatioDefinable V f) (e : ∀ π τ, g π τ = f π τ) : IsLogRatioDefinable V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem sup_ratio_congr {f g : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f) (e : ∀ π τ, g π τ = f π τ) : IsRatioOfValuationSuprema V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem sup_ratio_nonneg {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  rw [(e π τ).2]
  exact div_nonneg (Real.iSup_nonneg fun _ => τ.v.nonneg _) (Real.iSup_nonneg fun _ => τ.v.nonneg _)

theorem exists_log_repr {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsLogRatioDefinable V f) : ∃ (n : P → ℕ) (g : ∀ π, ValuedPoint (V π) → ℝ), ShiftChainCondition n ∧
    IsRatioOfValuationSuprema V g ∧ (∀ π τ, 0 < g π τ) ∧ ∀ π τ, ((n π : ℝ) + 1) * f π τ = Real.log (g π τ) := by
  obtain ⟨I, J, S, T, n, hn, hS, hT, e⟩ := h
  refine ⟨n, fun π τ => (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j), hn,
    ⟨I, J, S, T, hS, hT, fun π τ => ⟨(e π τ).2.1, rfl⟩⟩, fun π τ => ?_, fun π τ => ?_⟩
  · have := hS.1.1 π
    have := hT.1.1 π
    exact div_pos (iSup_abs_pos_of_ne_zero3 τ.v _ (e π τ).1) (iSup_abs_pos_of_ne_zero3 τ.v _ (e π τ).2.1)
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2.2, Real.log_div (iSup_abs_pos_of_ne_zero3 τ.v _ (e π τ).1).ne' (iSup_abs_pos_of_ne_zero3 τ.v _ (e π τ).2.1).ne']

theorem logRatio_of_log {f g : ∀ π, ValuedPoint (V π) → ℝ} {n : P → ℕ} (hn : ShiftChainCondition n) (hg : IsRatioOfValuationSuprema V g) (hp : ∀ π τ, 0 < g π τ)
    (e : ∀ π τ, ((n π : ℝ) + 1) * f π τ = Real.log (g π τ)) : IsLogRatioDefinable V f := by
  obtain ⟨I, J, S, T, hS, hT, eg⟩ := hg
  refine ⟨I, J, S, T, n, hn, hS, hT, fun π τ => ?_⟩
  have := hS.1.1 π
  have := hT.1.1 π
  have hT0 := iSup_abs_pos_of_ne_zero3 τ.v _ (eg π τ).1
  have hS0 : 0 < ⨆ i, τ.v (S π τ i) := by
    have h := hp π τ
    rw [(eg π τ).2] at h
    exact (div_pos_iff_of_pos_right hT0).1 h
  refine ⟨fun h0 => ?_, (eg π τ).1, ?_⟩
  · rw [h0] at hS0
    simp at hS0
  · rw [e, (eg π τ).2, Real.log_div hS0.ne' hT0.ne']

theorem log_truncation_eq (x : ℝ) (hx : 0 ≤ x) : Real.log (max x 1 * (max x⁻¹ 1)⁻¹) = Real.log x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp
  rcases le_total x 1 with h1 | h1
  · rw [max_eq_right h1, max_eq_left (one_le_inv₀ h |>.2 h1), inv_inv, one_mul]
  · rw [max_eq_left h1, max_eq_right (inv_le_one_of_one_le₀ h1), inv_one, mul_one]

theorem truncation_pos (x : ℝ) : 0 < max x 1 * (max x⁻¹ 1)⁻¹ :=
  mul_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))

theorem log_max (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem iInf_log {ι : Type} [Finite ι] [Nonempty ι] (G : ι → ℝ) (hG : ∀ i, 0 < G i) :
    ⨅ i, Real.log (G i) = Real.log (⨅ i, G i) := by
  obtain ⟨i₀, e⟩ := exists_eq_ciInf_of_finite (f := G)
  rw [← e]
  refine le_antisymm (ciInf_le (Set.finite_range _).bddBelow i₀) (le_ciInf fun i => ?_)
  exact Real.log_le_log (hG i₀) (e ▸ ciInf_le (Set.finite_range G).bddBelow i)

end LogRatioDefinability
end ArithmeticCore.Vojta
