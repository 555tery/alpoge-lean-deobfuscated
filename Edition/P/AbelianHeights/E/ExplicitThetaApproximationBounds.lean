/- Reading edition
Defines explicit level thresholds and uniform estimates for weighted theta tails and real
translates, and proves monotonicity and size bounds for the controlling constants.
-/

module
public import P.AbelianHeights.W.WeightedThetaSumsAndSiegelReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

def symmetricIndexCount (g : ℕ) : ℕ := g * (g + 1) / 2

def reductionDenominatorBound (g : ℕ) : ℕ := 2 * (g + 1) ^ 2 * 4 ^ g * ((2 + 2 * g ^ 2 * 2 ^ g) ^ g + 1)

def thetaErrorDenominator (g : ℕ) : ℕ := 2 * (symmetricIndexCount g + 1).factorial * (symmetricIndexCount g + 1) * 2 ^ (symmetricIndexCount g + 1)

def thetaLevelThreshold (g D : ℕ) : ℕ := 1 + 4 * g * D ^ 2 + 48 * 3 ^ (g + 16 * g * D ^ 2) * D ^ 6 * thetaErrorDenominator g

def dual_height_jump (g : ℕ) : ℕ := 2 * thetaLevelThreshold g (reductionDenominatorBound g)

def WeightedThetaTailBound (g : ℕ) (c δ : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
    ∀ (v : Fin g → ℤ), (∀ j, |v j| ≤ 1) → ∀ s : Multiset (Fin g), s.card ≤ 2 →
      ‖weightedCosetThetaSum s M τ (fun j => (v j : ℝ) / M) 0 -
          multisetMonomial s (fun j => (v j : ℝ) / M) * thetaExpTerm τ 0 fun j => (v j : ℝ) / M‖ ≤
        δ / M ^ 2 * ‖thetaExpTerm τ 0 fun j => (v j : ℝ) / M‖

def RealTranslateThetaLowerBound (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, IsReducedSiegel c τ →
    ∀ (u b : Fin g → ℝ), (∀ j, |(M : ℝ) * u j| ≤ 1) →
      ‖thetaExpTerm τ 0 u‖ / 2 ≤ ‖weightedCosetThetaSum 0 M τ u fun j => (b j : ℂ)‖

def UniformThetaEstimates (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ g' ≤ g, WeightedThetaTailBound g' c (1 / thetaErrorDenominator g') M ∧ RealTranslateThetaLowerBound g' c M

theorem IsReducedSiegel.lower_left_trace_eq_zero {g : ℕ} {c c' : ℝ} (h : c' ≤ c) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : IsReducedSiegel c τ) :
    IsReducedSiegel c' τ := by
  obtain ⟨hS, hq, hd, ho⟩ := hτ
  refine ⟨hS, fun x => ?_, fun j => h.trans (hd j), fun i j => ?_⟩
  · have h0 : 0 ≤ ∑ j, (τ j j).im * x j ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg hS.2.diag_pos.le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h h0).trans (hq x)
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (ho i j)

theorem WeightedThetaTailBound.mono {g M : ℕ} {c δ δ' : ℝ} (h : WeightedThetaTailBound g c δ M) (hδ : δ ≤ δ') :
    WeightedThetaTailBound g c δ' M := by
  intro τ hτ v hV s hs
  refine (h τ hτ v hV s hs).trans ?_
  gcongr

theorem UniformThetaEstimates.mono {g g' M : ℕ} {c c' : ℝ} (h : UniformThetaEstimates g c M) (hg : g' ≤ g) (hc : c ≤ c') :
    UniformThetaEstimates g' c' M := by
  intro g'' hGLe
  obtain ⟨h₁, h₂⟩ := h g'' (hGLe.trans hg)
  exact ⟨fun τ hτ => h₁ τ (IsReducedSiegel.lower_left_trace_eq_zero hc hτ), fun τ hτ => h₂ τ (IsReducedSiegel.lower_left_trace_eq_zero hc hτ)⟩

theorem two_le_theta_error_denominator (g : ℕ) : 2 ≤ thetaErrorDenominator g := by
  unfold thetaErrorDenominator
  have h₁ := (symmetricIndexCount g + 1).factorial_pos
  have h₂ : 0 < 2 ^ (symmetricIndexCount g + 1) := by positivity
  have h₃ : 0 < symmetricIndexCount g + 1 := Nat.succ_pos _
  calc 2 = 2 * 1 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

theorem card_option_symmetric_index (g : ℕ) : Fintype.card (Option (SymmetricIndex g)) = symmetricIndexCount g + 1 := by
  rw [Fintype.card_option, symmetricIndexCount, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card,
    Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

theorem reduction_denominator_bound_pos (g : ℕ) : 0 < reductionDenominatorBound g := by
  unfold reductionDenominatorBound
  positivity

theorem reduction_denominator_bound_mono {g g' : ℕ} (h : g' ≤ g) : reductionDenominatorBound g' ≤ reductionDenominatorBound g := by
  unfold reductionDenominatorBound
  have hb : 2 + 2 * g' ^ 2 * 2 ^ g' ≤ 2 + 2 * g ^ 2 * 2 ^ g := by
    have := Nat.pow_le_pow_right (show 2 > 0 by norm_num) h
    gcongr
  have hp : (2 + 2 * g' ^ 2 * 2 ^ g') ^ g' ≤ (2 + 2 * g ^ 2 * 2 ^ g) ^ g :=
    (Nat.pow_le_pow_left hb g').trans (Nat.pow_le_pow_right (by positivity) h)
  have h4 := Nat.pow_le_pow_right (show 4 > 0 by norm_num) h
  gcongr

theorem theta_error_denominator_mono {g g' : ℕ} (h : g' ≤ g) : thetaErrorDenominator g' ≤ thetaErrorDenominator g := by
  have hs : symmetricIndexCount g' + 1 ≤ symmetricIndexCount g + 1 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))) 1
  unfold thetaErrorDenominator
  have h₁ := Nat.factorial_le hs
  have h₂ := Nat.pow_le_pow_right (show 2 > 0 by norm_num) hs
  gcongr

end ArithmeticCore.AbelianHeights2
