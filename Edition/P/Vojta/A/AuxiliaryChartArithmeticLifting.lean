/- Reading edition
Uses a special evaluation of the root derivative power sum and bounds at finite and
infinite places to transfer the arithmetic conclusion from an auxiliary chart.
-/

module
public import P.Vojta.U.UnramifiedPeriodReductionFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory ArithmeticCore.V Polynomial NumberField

theorem coeff_X_sub_one_mul_X_pow {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']

theorem aeval_loss_weight_at_neg_one_eq_one {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : RepresentsLossWeightPowerSum E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeff_X_sub_one_mul_X_pow]
  have h0 : lossWeight ε 0 = 1 := by
    rw [lossWeight, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, lossWeight ε i.succ = 0 := fun i => by
    simp [lossWeight, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']

theorem finite_place_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i

theorem infinite_place_le_one_of_cases {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i

theorem auxiliary_chart_lifting : auxiliaryChartLiftingStatement := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE hEAux hτ hℬ hB r hr
  obtain ⟨ρ, hρ, hB⟩ := hB r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc hCoeffBound htJ hComparisonStep hDNe hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hWEval : (𝒜.W.map (evaluationHom2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (evaluationHom2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact hEAux F c t ϑ hc hDNe hW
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
    refine h hDNe hWEval hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hWitness := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hWitness
  rw [ht't] at hWitness
  simp only [show t' (.inr none) = ϑ from rfl] at hWitness
  obtain ⟨u, hu, -, hWitness⟩ := hWitness
  have hη : (𝒜.W.map (evaluationHom2 c t)).eval ϑ * u = 0 := by rw [hWEval, zero_mul]
  have hAD : evaluationHom2 c t 𝒜.D ≠ 0 := hDNe
  have hRatioEq : ∀ f, evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D = evalCoeffPoly c t ϑ (𝒜.β f) / evaluationHom2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hUnique, -⟩ := hWitness f
    have h := hUnique (evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F), (∀ w, evaluationHom2 c t' ℬ.D * Z w = evalCoeffPoly c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalCoeffPoly c t ϑ (𝒜.z f i) / evaluationHom2 c t 𝒜.D := by
    intro f Z hDataZ
    obtain ⟨hBetaUnit, -, hStrict⟩ := hWitness f
    obtain ⟨h1, h2, h3, h4⟩ := hStrict Z hDataZ
    simp only [hη, neg_zero] at h1 h2 h3
    have hBetaNe : ((𝒜.β f).map (evaluationHom2 c t)).eval ϑ ≠ 0 := hBetaUnit.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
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
  have hDataZ : ∀ f w, evaluationHom2 c t' ℬ.D * (evalCoeffPoly c t' 0 (ℬ.z f w) / evaluationHom2 c t' ℬ.D) = evalCoeffPoly c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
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
    have h := hRatioEq f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact finite_place_le_one_of_cases w (hzf w) (key (b w) _ (hDataZ (b w)) i)
  · intro v i
    exact infinite_place_le_one_of_cases v (hzi v) (key (a v) _ (hDataZ (a v)) i)
  · rw [show (fun f => evalCoeffPoly c t' 0 (ℬ.β f) / evaluationHom2 c t' ℬ.D) = _ from funext hRatioEq]
    exact hδ

end ArithmeticCore.V.PeriodRepresentation
