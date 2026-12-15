/- Reading edition
Shows that log ratio definable functions are closed under reindexing, logarithms of
ratios, zero, sums, negation, rational scalar multiples, maxima and infima over small
families, assembling the log ratio rules.
-/

import P.Vojta.L.LogRatioDefinability
noncomputable section
namespace ArithmeticCore.Vojta
open scoped Classical

namespace LogRatioDefinability
variable {P : Type} [HasSize P] {V : P → Type}

theorem logRatio_pull (hm : RatioClosureRules) {P' : Type} [HasSize P'] {ρ : P' → P} {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsLogRatioDefinable V f)
    (hρ : ShiftChainCondition ρ) : IsLogRatioDefinable (fun π => V (ρ π)) fun π => f (ρ π) := by
  obtain ⟨n, g, t, hg, p, e⟩ := exists_log_repr h
  exact logRatio_of_log (t.comp hρ) (hm.pull hg hρ) (fun π τ => p _ τ) fun π τ => e _ τ

theorem logRatio_log_of_ratio (hm : RatioClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} (hf : IsRatioOfValuationSuprema V f) :
    IsLogRatioDefinable V fun π τ => Real.log (f π τ) := by
  refine logRatio_of_log (n := fun _ => 0) (.const 0) (hm.mul (hm.max hf hm.one) (hm.inv (hm.max (hm.inv hf) hm.one)))
    (fun π τ => truncation_pos _) fun π τ => ?_
  rw [log_truncation_eq _ (sup_ratio_nonneg hf π τ)]
  simp

theorem logRatio_zero (hm : RatioClosureRules) : IsLogRatioDefinable V fun _ _ => 0 :=
  logRatio_of_log (n := fun _ => 0) (.const 0) hm.one (fun _ _ => one_pos) fun π τ => by simp

theorem logRatio_add (hm : RatioClosureRules) {f₁ f₂ : ∀ π, ValuedPoint (V π) → ℝ} (h₁ : IsLogRatioDefinable V f₁) (h₂ : IsLogRatioDefinable V f₂) :
    IsLogRatioDefinable V fun π τ => f₁ π τ + f₂ π τ := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := exists_log_repr h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := exists_log_repr h₂
  refine logRatio_of_log (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.mul (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => mul_pos (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _)) fun π τ => ?_
  rw [Real.log_mul (pow_pos (p₁ π τ) _).ne' (pow_pos (p₂ π τ) _).ne', Real.log_pow, Real.log_pow, ← e₁, ← e₂]
  push_cast
  ring

theorem logRatio_neg (hm : RatioClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} (h : IsLogRatioDefinable V f) : IsLogRatioDefinable V fun π τ => -f π τ := by
  obtain ⟨n, g, t, m, p, e⟩ := exists_log_repr h
  refine logRatio_of_log t (hm.inv m) (fun π τ => inv_pos.2 (p π τ)) fun π τ => ?_
  rw [Real.log_inv, ← e, mul_neg]

theorem logRatio_rational_const_mul (hm : RatioClosureRules) {f : ∀ π, ValuedPoint (V π) → ℝ} {c : P → ℝ} (n : P → ℕ) (h : IsLogRatioDefinable V f)
    (hc : ShiftChainCondition c) (hn : ShiftChainCondition n) (hi : ∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) :
    IsLogRatioDefinable V fun π τ => c π * f π τ := by
  obtain ⟨m, g, t, hg, p, e⟩ := exists_log_repr h
  have hTauFixTwo : ShiftChainCondition fun π => (n π : ℝ) * c π := hn.nat_cast_real.real_mul hc
  refine logRatio_of_log (n := fun π => n π * (m π + 1) - 1) (hn.mul (t.add (.const 1))).sub2
    (hm.mul (hm.pow hg hTauFixTwo.nat_ceil) (hm.pow (hm.inv hg) hTauFixTwo.neg2.nat_ceil))
    (fun π τ => mul_pos (pow_pos (p π τ) _) (pow_pos (inv_pos.2 (p π τ)) _)) fun π τ => ?_
  obtain ⟨hnNonneg, a, ha⟩ := hi π
  have hk : (⌈(n π : ℝ) * c π⌉₊ : ℝ) - (⌈-((n π : ℝ) * c π)⌉₊ : ℝ) = (n π : ℝ) * c π := by
    rw [ha, ← Int.cast_neg, Nat.ceil_intCast, Nat.ceil_intCast]
    exact_mod_cast Int.toNat_sub_toNat_neg a
  have hN : ((n π * (m π + 1) - 1 : ℕ) : ℝ) + 1 = (n π : ℝ) * ((m π : ℝ) + 1) := by
    have : 1 ≤ n π * (m π + 1) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hnNonneg (Nat.succ_ne_zero _))
    rw [← Nat.cast_add_one, Nat.sub_add_cancel this]
    push_cast
    ring
  rw [Real.log_mul (pow_pos (p π τ) _).ne' (pow_pos (inv_pos.2 (p π τ)) _).ne', Real.log_pow, Real.log_pow,
    Real.log_inv, ← e, hN]
  linear_combination (-((m π : ℝ) + 1) * f π τ) * hk

theorem logRatio_max (hm : RatioClosureRules) {f₁ f₂ : ∀ π, ValuedPoint (V π) → ℝ} (h₁ : IsLogRatioDefinable V f₁) (h₂ : IsLogRatioDefinable V f₂) :
    IsLogRatioDefinable V fun π τ => max (f₁ π τ) (f₂ π τ) := by
  obtain ⟨n₁, g₁, t₁, m₁, p₁, e₁⟩ := exists_log_repr h₁
  obtain ⟨n₂, g₂, t₂, m₂, p₂, e₂⟩ := exists_log_repr h₂
  refine logRatio_of_log (n := fun π => n₁ π * n₂ π + n₁ π + n₂ π) (((t₁.mul t₂).add t₁).add t₂)
    (hm.max (hm.pow m₁ (t₂.add (.const 1))) (hm.pow m₂ (t₁.add (.const 1))))
    (fun π τ => lt_max_of_lt_left (pow_pos (p₁ π τ) _)) fun π τ => ?_
  rw [log_max _ _ (pow_pos (p₁ π τ) _) (pow_pos (p₂ π τ) _), Real.log_pow, Real.log_pow, ← e₁, ← e₂,
    mul_max_of_nonneg _ _ (by positivity)]
  congr 1 <;> push_cast <;> ring

theorem logRatio_iInf (ha : AlgebraicClosureRules) (hm : RatioClosureRules) {I : P → Type} {f : ∀ π, ValuedPoint (V π) → I π → ℝ} (hI : IsAdmissible8 I)
    (hf : IsLogRatioDefinable (fun p : Σ π, I π => V p.1) fun p τ => f p.1 τ p.2) : IsLogRatioDefinable V fun π τ => ⨅ i, f π τ i := by
  obtain ⟨n, g, t, hg, p, e⟩ := exists_log_repr hf
  obtain ⟨c, hScaledBound, hc⟩ := t.exists_uniform_sigma_size_bound
  have param_M_bounded : ShiftChainCondition fun π => (c π + 1).factorial := (hScaledBound.add (.const 1)).factorial2
  have hq : ShiftChainCondition fun q : (Σ π, I π) => (c q.1 + 1).factorial / (n q + 1) := (param_M_bounded.comp (ShiftChainCondition.sigma2 .id')).isBetweenAt_of_affine
  have hG := hm.pow hg hq
  have hH := (hm.many (f := fun π τ i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) hI (by
    intro P' _ ρ t' i
    exact hm.pull hG (ρ := fun π => (⟨ρ π, i π⟩ : Σ π, I π)) (t'.sigma_mk i))).2.1
  have hE : IsRatioOfValuationSuprema V fun π τ => τ.v ((if IsEmpty (I π) then 1 else 0 : ℕ) : τ.k) :=
    hm.atom (ha.nat ((ShiftChainCondition.const 1).of_le2 fun π => by split_ifs <;> simp))
  refine logRatio_of_log (n := fun π => (c π + 1).factorial - 1) param_M_bounded.sub2 (hm.max hH hE) (fun π τ => ?_) fun π τ => ?_
  · by_cases h0 : IsEmpty (I π)
    · refine lt_max_of_lt_right ?_
      rw [if_pos h0]
      simp
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      obtain ⟨i₀, e₀⟩ := exists_eq_ciInf_of_finite
        (f := fun i => g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)))
      exact lt_max_of_lt_left (e₀ ▸ pow_pos (p ⟨π, i₀⟩ τ) _)
  · have hM : (((c π + 1).factorial - 1 : ℕ) : ℝ) + 1 = ((c π + 1).factorial : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.factorial_pos _)]
    rw [hM]
    by_cases h0 : IsEmpty (I π)
    · rw [Real.iInf_of_isEmpty, Real.iInf_of_isEmpty, if_pos h0, mul_zero, Nat.cast_one, τ.v.map_one,
        max_eq_right zero_le_one, Real.log_one]
    · have : Nonempty (I π) := not_isEmpty_iff.1 h0
      have := hI.1 π
      have hPowPos : ∀ i, 0 < g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1)) := fun i => pow_pos (p ⟨π, i⟩ τ) _
      have key : ∀ i, ((c π + 1).factorial : ℝ) * f π τ i =
          Real.log (g ⟨π, i⟩ τ ^ ((c π + 1).factorial / (n ⟨π, i⟩ + 1))) := fun i => by
        have chartData4 : ((n ⟨π, i⟩ : ℝ) + 1) * f π τ i = Real.log (g ⟨π, i⟩ τ) := e ⟨π, i⟩ τ
        have hd : n ⟨π, i⟩ + 1 ∣ (c π + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos _) (Nat.succ_le_succ (hc π i))
        rw [Real.log_pow, ← chartData4, ← mul_assoc]
        congr 1
        rw [← Nat.cast_add_one, ← Nat.cast_mul, Nat.div_mul_cancel hd]
      rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg _), iInf_congr key, iInf_log _ hPowPos, if_neg h0, Nat.cast_zero,
        τ.v.map_zero, max_eq_left (Real.iInf_nonneg fun i => (hPowPos i).le)]

end LogRatioDefinability

open LogRatioDefinability in
theorem log_ratio_rules_statement_holds : logRatioRulesStatement := by
  intro ha hm
  refine
    { pull := fun h t => logRatio_pull hm h t
      log := fun hf => logRatio_log_of_ratio hm hf
      zero := logRatio_zero hm
      add := fun h₁ h₂ => logRatio_add hm h₁ h₂
      sub := fun h₁ h₂ => logRatio_congr (logRatio_add hm h₁ (logRatio_neg hm h₂)) fun _ _ => sub_eq_add_neg _ _
      neg := fun h => logRatio_neg hm h
      smul := fun n h hc hn hi => logRatio_rational_const_mul hm n h hc hn hi
      max := fun h₁ h₂ => logRatio_max hm h₁ h₂
      min := fun h₁ h₂ => logRatio_congr (logRatio_neg hm (logRatio_max hm (logRatio_neg hm h₁) (logRatio_neg hm h₂))) fun _ _ => by
        rw [max_neg_neg, neg_neg]
      inf := ?_ }
  intro P _ V I f hI hf
  exact logRatio_iInf ha hm hI (hf (Σ π, I π) Sigma.fst (ShiftChainCondition.sigma2 .id') Sigma.snd)

end ArithmeticCore.Vojta
