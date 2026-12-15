/- Reading edition
Proves the auxiliary height transfer statement, showing that height algebraicity bounds
for an extended auxiliary structure descend to the original structure under unramified and
power-sum hypotheses.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
import P.Vojta.A.AuxiliaryChartArithmeticLifting

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory ArithmeticCore.V ArithmeticCore.V.PeriodRepresentation Polynomial NumberField

theorem auxiliary_height_transfer : PeriodTransferOfLevelDownwardClosure := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C r ρ hE hProjection hτ hℬ hB F _ _ hd J c t ϑ a b hD hc hCoeffBound htJ hComparisonStep
    hDNe2 hW hβ hzf hzi hδ
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hWEval : (𝒜.W.map (evaluationHom2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (evaluationHom2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact hProjection F c t ϑ hc hDNe2 hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalCoeffPoly, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := aeval_loss_weight_at_neg_one_eq_one hN hE hτ F
  have hBD : evaluationHom2 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDNe2 hWEval hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hWitness := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hWitness
  rw [ht't] at hWitness
  simp only [show t' (.inr none) = ϑ from rfl] at hWitness
  obtain ⟨u, hu, -, hWitness⟩ := hWitness
  have hη : (𝒜.W.map (evaluationHom2 c t)).eval ϑ * u = 0 := by rw [hWEval, zero_mul]
  have hAD : evaluationHom2 c t 𝒜.D ≠ 0 := hDNe2
  have hRatio : ∀ f, evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D =
      evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hUnique, -⟩ := hWitness f
    have h := hUnique (evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F),
      (∀ w, evaluationHom2 c t' ℬ.D * Z w = evalCoeffPoly c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D := by
    intro f Z hDataZ
    obtain ⟨hBetaUnit, -, hStrict⟩ := hWitness f
    obtain ⟨h1, h2, h3, h4⟩ := hStrict Z hDataZ
    simp only [hη, neg_zero] at h1 h2 h3
    have hBetaNe : ((𝒜.β f).map (evaluationHom2 c t)).eval ϑ ≠ 0 := hBetaUnit.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hBetaNe (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hBetaNe)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hDataZ : ∀ f w, evaluationHom2 c t' ℬ.D * (evalCoeffPoly c t' 0 (ℬ.z f w) / evaluationHom2 c t' ℬ.D) =
      evalCoeffPoly c t' 0 (ℬ.z f w) := fun f w => by field_simp
  have hZeroHeightBound : StatementData.ht (0 : F) ≤ C * J := by
    have h0 : StatementData.ht (0 : F) = 0 := by simp [StatementData.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ StatementData.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hComparisonStep
  refine hB F hd J c t' 0 a b hD hc hCoeffBound ?_ hZeroHeightBound hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hComparisonStep, htJ _]
  · rw [evalCoeffPoly, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hRatio f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_le_one_of_cases w (hzf w) (key (b w) _ (hDataZ (b w)) i)
  · intro v i
    exact infinite_place_le_one_of_cases v (hzi v) (key (a v) _ (hDataZ (a v)) i)
  · rw [show (fun f => evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D) = _ from funext hRatio]
    exact hδ

end ArithmeticCore.V.Vojta.TransferCertificate
