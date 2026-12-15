/- Reading edition
Shows functions expressible as ratios of suprema of absolute values are closed under
extensionality, quotients, pullback, products, inverses, maxima and finite products, and
are nonnegative.
-/

import P.Vojta.S.SupremumOfAbsoluteValuesClosure
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace SupRatioClosure
variable {P : Type} [HasSize P] {V : P → Type}

theorem supRatio_congr {f g : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f) (e : ∀ π τ, g π τ = f π τ) : IsRatioOfValuationSuprema V g := by
  have : g = f := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem exists_inr_of_not_exists_inl {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem supRatio_of_div {f a b : ∀ π, ValuedPoint (V π) → ℝ} (h₁ : IsSupOfAbsoluteValues V a) (h₂ : IsSupOfAbsoluteValues V b) (hb : ∀ π τ, b π τ ≠ 0)
    (e : ∀ π τ, f π τ = a π τ / b π τ) : IsRatioOfValuationSuprema V f := by
  obtain ⟨I, S, hS, hFactorEq2⟩ := h₁
  obtain ⟨J, T, hT, hIdentity5⟩ := h₂
  refine ⟨I, J, S, T, hS, hT, fun π τ => ⟨fun h0 => hb π τ ?_, by rw [e, hFactorEq2, hIdentity5]⟩⟩
  rw [hIdentity5, h0]
  simp

theorem exists_supRatio_repr {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f) : ∃ a b : ∀ π, ValuedPoint (V π) → ℝ, IsSupOfAbsoluteValues V a ∧ IsSupOfAbsoluteValues V b ∧
    (∀ π τ, 0 < b π τ) ∧ ∀ π τ, f π τ = a π τ / b π τ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := h
  refine ⟨fun π τ => ⨆ i, τ.v (S π τ i), fun π τ => ⨆ j, τ.v (T π τ j), ⟨I, S, hS, fun _ _ => rfl⟩,
    ⟨J, T, hT, fun _ _ => rfl⟩, fun π τ => ?_, fun π τ => (e π τ).2⟩
  have := hT.1.1 π
  exact iSup_abs_pos_of_ne_zero2 τ.v _ (e π τ).1

theorem supRatio_nonneg {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f) (π) (τ) : 0 ≤ f π τ := by
  obtain ⟨a, b, h₁, -, hb, e⟩ := exists_supRatio_repr h
  rw [e]
  exact div_nonneg (h₁.nonneg2 π τ) (hb π τ).le

theorem supRatio_pull (ha : AlgebraicClosureRules) {P' : Type} [HasSize P'] {ρ : P' → P} {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsRatioOfValuationSuprema V f)
    (t : ShiftChainCondition ρ) : IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := exists_supRatio_repr h
  exact supRatio_of_div (IsSupOfAbsoluteValues.pull ha h₁ t) (IsSupOfAbsoluteValues.pull ha h₂ t) (fun π τ => (hb _ τ).ne') fun π τ => e _ τ

theorem supRatio_mul (ha : AlgebraicClosureRules) {f g : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsRatioOfValuationSuprema V f) (hg : IsRatioOfValuationSuprema V g) :
    IsRatioOfValuationSuprema V fun π τ => f π τ * g π τ := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := exists_supRatio_repr hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := exists_supRatio_repr hg
  refine supRatio_of_div (IsSupOfAbsoluteValues.mul ha h₁ h₃) (IsSupOfAbsoluteValues.mul ha h₂ h₄) (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', div_mul_div_comm]

theorem supRatio_inv (ha : AlgebraicClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsRatioOfValuationSuprema V f) : IsRatioOfValuationSuprema V fun π τ => (f π τ)⁻¹ := by
  obtain ⟨I, J, S, T, hS, hT, e⟩ := hf
  have hA : IsSupOfAbsoluteValues V fun π τ => ⨆ i, τ.v (S π τ i) := ⟨I, S, hS, fun _ _ => rfl⟩
  have hB : IsSupOfAbsoluteValues V fun π τ => ⨆ j, τ.v (T π τ j) := ⟨J, T, hT, fun _ _ => rfl⟩
  refine supRatio_of_div (IsSupOfAbsoluteValues.mul ha hB (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha (ha.ite hS ha.zero ha.one)))
    (IsSupOfAbsoluteValues.max ha hA (IsSupOfAbsoluteValues.of_bounded_annihilating_polynomial ha (ha.ite hS ha.one ha.zero))) (fun π τ => ?_) fun π τ => ?_
  · have := hS.1.1 π
    by_cases h0 : S π τ = 0
    · rw [if_pos h0, τ.v.map_one]
      exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
    · rw [if_neg h0, τ.v.map_zero]
      exact (lt_of_lt_of_le (iSup_abs_pos_of_ne_zero2 τ.v _ h0) (le_max_left _ _)).ne'
  · have := hS.1.1 π
    have := hT.1.1 π
    rw [(e π τ).2]
    by_cases h0 : S π τ = 0
    · simp [h0]
    · rw [if_neg h0, if_neg h0, τ.v.map_one, τ.v.map_zero, mul_one,
        max_eq_left (Real.iSup_nonneg fun _ => τ.v.nonneg _), inv_div]

theorem supRatio_max (ha : AlgebraicClosureRules) {f g : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsRatioOfValuationSuprema V f) (hg : IsRatioOfValuationSuprema V g) :
    IsRatioOfValuationSuprema V fun π τ => max (f π τ) (g π τ) := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := exists_supRatio_repr hf
  obtain ⟨c, d, h₃, h₄, hd, e'⟩ := exists_supRatio_repr hg
  refine supRatio_of_div (IsSupOfAbsoluteValues.max ha (IsSupOfAbsoluteValues.mul ha h₁ h₄) (IsSupOfAbsoluteValues.mul ha h₃ h₂)) (IsSupOfAbsoluteValues.mul ha h₂ h₄)
    (fun π τ => (mul_pos (hb π τ) (hd π τ)).ne') fun π τ => ?_
  rw [e, e', ← max_div_div_right (mul_pos (hb π τ) (hd π τ)).le, mul_div_mul_right _ _ (hd π τ).ne',
    mul_comm (b π τ) (d π τ), mul_div_mul_right _ _ (hb π τ).ne']

theorem supRatio_prod (ha : AlgebraicClosureRules) {I : P → Type} {F : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (hF : IsRatioOfValuationSuprema (fun p : Σ π, I π => V p.1) fun p τ => F p.1 τ p.2) (s : ∀ π, Finset (I π)) :
    IsRatioOfValuationSuprema V fun π τ => ∏ i ∈ s π, F π τ i := by
  obtain ⟨a, b, h₁, h₂, hb, e⟩ := exists_supRatio_repr hF
  refine supRatio_of_div (IsSupOfAbsoluteValues.abelianProd ha (F := fun π τ i => a ⟨π, i⟩ τ) hI h₁ s)
    (IsSupOfAbsoluteValues.abelianProd ha (F := fun π τ i => b ⟨π, i⟩ τ) hI h₂ s)
    (fun π τ => (Finset.prod_pos fun i _ => hb ⟨π, i⟩ τ).ne') fun π τ => ?_
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => e ⟨π, i⟩ τ

end SupRatioClosure
end ArithmeticCore.Vojta
