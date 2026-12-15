/- Reading edition
Reduces monomials by weight induction and combines their remainders to obtain a congruent
polynomial with bounded exponents and the original weight bound.
-/

import P.Elimination.W.WeightedPolynomialEliminationPrinciples

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma support_mul_coeff_decomposition {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma combined_weight_bound_add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : HasCombinedWeightBound w u F y) (hF' : HasCombinedWeightBound w u F' y) : HasCombinedWeightBound w u (F + F') y := by
  classical
  intro β i m hm
  have hCoeffAdd : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [hCoeffAdd] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma combined_weight_bound_neg {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : HasCombinedWeightBound w u F y) : HasCombinedWeightBound w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma combined_weight_bound_monomial {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    HasCombinedWeightBound w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def HasWeightedRemainder (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ HasCombinedWeightBound w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma zero_has_weighted_remainder : HasWeightedRemainder w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma HasWeightedRemainder.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasWeightedRemainder w u a G y F) (hF' : HasWeightedRemainder w u a G y F') : HasWeightedRemainder w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF
  obtain ⟨R', hR', hRemainder, hControl⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, combined_weight_bound_add hRProperty hControl⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hRRep2 hRemainder

private lemma HasWeightedRemainder.neg2 {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : HasWeightedRemainder w u a G y F) : HasWeightedRemainder w u a G y (-F) := by
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, combined_weight_bound_neg hRProperty⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hRRep2

private lemma HasWeightedRemainder.of_sub_mem_ideal {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : HasWeightedRemainder w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : HasWeightedRemainder w u a G y F := by
  obtain ⟨R, hR, hRRep2, hRProperty⟩ := hF'
  refine ⟨R, hR, ?_, hRProperty⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hRRep2

private lemma sum_has_weighted_remainder {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, HasWeightedRemainder w u a G y (F i)) : HasWeightedRemainder w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => HasWeightedRemainder.add) zero_has_weighted_remainder hF

private lemma monomial_has_weighted_remainder {g : ℕ} (hG : HasWeightedPurePowerLeads u a g G) (hComponentCondition : ∀ v,
    HasCombinedWeightBound w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → HasWeightedRemainder w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hBeta hc
  by_cases hBetaLt3 : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, combined_weight_bound_monomial hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact hBetaLt3
  push Not at hBetaLt3
  obtain ⟨v, hALeBeta⟩ := hBetaLt3
  obtain ⟨hav, hCoeffWeight⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hALeBeta)).symm
  have hWeightEq : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : HasWeightedRemainder w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sum_has_weighted_remainder _ _ fun γ hγ => ?_
    have hGammaWeight := hCoeffWeight γ hγ
    have hSingleNeGamma : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hGammaWeight
      exact lt_irrefl _ hGammaWeight
    have hCoeffEq : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hSingleNeGamma]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hBeta, map_add, hWeightEq]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := support_mul_coeff_decomposition hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hComponentCondition v γ k m₂ (hCoeffEq ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.neg2.of_sub_mem_ideal ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem weightedRemainderBound : WeightedBoxRemainder := by
  intro σ φ K _ _ w u a g y G F hG hComponentCondition hF
  classical
  rw [as_sum F]
  exact sum_has_weighted_remainder _ _ fun β _ => monomial_has_weighted_remainder hG hComponentCondition _ β
      _ rfl fun i m hm => hF β i m hm

end ArithmeticCore.PolynomialElimination
