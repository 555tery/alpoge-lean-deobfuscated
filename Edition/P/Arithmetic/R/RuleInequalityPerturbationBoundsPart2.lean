/- Reading edition
Transfers valuation errors to relative values and weighted rule inequalities, then bounds
the combined approximation error by 1/m.
-/

import P.Arithmetic.L.LiftedRuleEstimateSpecifications

namespace ArithmeticCore.E.LiftedConstraints
open AuxiliaryTheory

theorem rel_diff_le_of_val_bounds : relativeValuePerturbationBound := by
  intro L₁ L₂ _ _ _ _ a b a' b' α β ha hb
  have e : ValuedLattice.rel a b - ValuedLattice.rel a' b' =
      (ValuedLattice.val a - ValuedLattice.val a') - (ValuedLattice.val (a ⊓ b) - ValuedLattice.val (a' ⊓ b')) := by
    simp only [ValuedLattice.rel]; ring
  rw [e]
  have h := abs_sub (ValuedLattice.val a - ValuedLattice.val a') (ValuedLattice.val (a ⊓ b) - ValuedLattice.val (a' ⊓ b'))
  linarith

theorem weighted_pair_sum_perturbation_le {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (δ : ℝ) :
    (∀ f ∈ pl, 0 ≤ c f) → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      (pl.map fun f => c f * (a' f + b' f)).sum + 2 * δ * (pl.map c).sum := by
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (by simp)
    obtain ⟨ha, hb⟩ := hab x (by simp)
    have ih4 := ih (fun f hf => hc f (by simp [hf])) (fun f hf => hab f (by simp [hf]))
    have h1 : a x - a' x ≤ δ := (abs_le.mp ha).2
    have h2 : b x - b' x ≤ δ := (abs_le.mp hb).2
    have hx : c x * (a x + b x) ≤ c x * (a' x + b' x) + 2 * δ * c x := by nlinarith
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem rule_inequality_perturbation : weightedRulePerturbationBound := by
  intro α pl c a b a' b' γ R R' e δ hδ hc hR hab hAux
  have hs := weighted_pair_sum_perturbation_le pl c a b a' b' δ hc hab
  have hS0 : 0 ≤ (pl.map c).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    exact hc f hf
  have hD : ((pl.map c).sum - γ) * (R' - R) ≤ |(pl.map c).sum - γ| * δ := by
    calc ((pl.map c).sum - γ) * (R' - R) ≤ |((pl.map c).sum - γ) * (R' - R)| := le_abs_self _
      _ = |(pl.map c).sum - γ| * |R' - R| := abs_mul _ _
      _ ≤ |(pl.map c).sum - γ| * δ :=
          mul_le_mul_of_nonneg_left (by rwa [abs_sub_comm]) (abs_nonneg _)
  have hsplit : ((pl.map c).sum - γ) * R' =
      ((pl.map c).sum - γ) * R + ((pl.map c).sum - γ) * (R' - R) := by ring
  rw [hsplit]
  nlinarith [hs, hAux, hD]

theorem combined_rule_error_le_inv_m : combinedRuleErrorBound := by
  intro k m C γ hBoxAvg hk hKM hmN hCNonneg hC hGamma hGammaBound
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKLeM : (k : ℝ) ≤ m := by exact_mod_cast hKM
  have hM : (1 : ℝ) ≤ m := le_trans hK hKLeM
  have hsN : 0 < hBoxAvg := by
    by_contra h; push_neg at h; nlinarith
  have hw : ((35 * m ^ 3 : ℕ) : ℝ) = 35 * (m : ℝ) ^ 3 := by push_cast; ring
  rw [hw]
  have hKSq : (k : ℝ) * k ≤ (m : ℝ) ^ 2 := by nlinarith
  have habs : |C - γ| ≤ (m : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 3 * (m : ℝ) ^ 2 := by linarith
  have e1 : 14 * (m : ℝ) * (35 * (m : ℝ) ^ 3) * (1 / (1200 * (m : ℝ) ^ 6)) / hBoxAvg =
      490 / (1200 * (m : ℝ) ^ 2 * hBoxAvg) := by
    field_simp; ring
  have h1 : 490 / (1200 * (m : ℝ) ^ 2 * hBoxAvg) ≤ 490 / (1200 * (m : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hmN (show (0 : ℝ) ≤ m by linarith)]
  have e2 : 2 * (35 * (m : ℝ) ^ 3 * (1 / (1200 * (m : ℝ) ^ 6))) = 70 / (1200 * (m : ℝ) ^ 3) := by
    field_simp; ring
  have h2 : (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3)) ≤ 210 / (1200 * (m : ℝ)) := by
    calc (|C - γ| + 2 * C) * (70 / (1200 * (m : ℝ) ^ 3))
        ≤ 3 * (m : ℝ) ^ 2 * (70 / (1200 * (m : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 210 / (1200 * (m : ℝ)) := by field_simp; ring
  have h3 : 490 / (1200 * (m : ℝ)) + 210 / (1200 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [e1, e2]
  linarith

end ArithmeticCore.E.LiftedConstraints
