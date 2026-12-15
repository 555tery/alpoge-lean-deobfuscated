/- Reading edition
Progressively removes conjugate-integrality and unit assumptions for elements fixed by the
decomposition group of a valuation subring, proving that their logarithmic differentials
descend to the base-field unit sublattice.
-/

import P.Arithmetic.G.GaloisConjugateLogDescent
import P.Arithmetic.D.DecompositionGroupSeparators
import P.Arithmetic.A.AlgebraicValuationPowerScaling

open KaehlerDifferential

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem log_deriv_mem_of_integral_conjugates (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    logDifferential2 k w ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, hThetaGen, hThetaLe3⟩ := exists_stabilizer_fixed_separating_unit (k := k) (K := K) O hk
  have hTheta : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : logDifferential2 k θ ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) := log_deriv_mem_of_strict_conjugates O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (hThetaGen σ hσ)
    · exact Or.inr (hThetaLe3 σ hσ)
  have h2 : logDifferential2 k (θ * w) ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) :=
    log_deriv_mem_of_strict_conjugates O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, hThetaGen σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (hThetaLe3 σ hσ) (hconj σ)
  have e : logDifferential2 k w = logDifferential2 k (θ * w) - logDifferential2 k θ := by rw [log_differential_mul4 hTheta hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem log_deriv_mem_of_unit_fixed (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    logDifferential2 k y ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := exists_shift_weighted_dist_le (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have hCardCast2 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have hSigmaAux5 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : logDifferential2 k (y - c)⁻¹ ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) :=
    log_deriv_mem_of_integral_conjugates hk hs (fun σ hσ => by rw [hSigmaAux5, hfix σ hσ]) fun σ => by
      rw [hSigmaAux5]
      exact (hCardCast2 σ).2.1
  have h2 : logDifferential2 k ((y - c)⁻¹ * y) ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) :=
    log_deriv_mem_of_integral_conjugates hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, hSigmaAux5, hfix σ hσ]) fun σ => by
      rw [map_mul, hSigmaAux5, mul_comm]
      exact (hCardCast2 σ).2.2.1
  have e : logDifferential2 k y = logDifferential2 k ((y - c)⁻¹ * y) - logDifferential2 k (y - c)⁻¹ := by rw [log_differential_mul4 hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open DecompositionLogDescent

theorem decomposition_fixed_log_descent : DecompositionFixedLogDescent := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [logDifferential2]
  obtain ⟨e, a, b, he, ha, hb, hWitness⟩ := exists_pow_valuation_ratio_of_base (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with hwDef4
  have hw : O.valuation w = 1 := by rw [hwDef4, map_div₀, hWitness, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have hFixedW2 : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [hwDef4, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have hdAux := log_deriv_mem_of_unit_fixed hk hw hFixedW2
  have hProdBound : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [hwDef4]
    field_simp
  have hsum : logDifferential2 k (algebraMap K E b) + e • logDifferential2 k y = logDifferential2 k (algebraMap K E a) + logDifferential2 k w := by
    rw [← log_differential_pow hy0, ← log_differential_mul4 hb' (pow_ne_zero e hy0), hProdBound, log_differential_mul4 ha' hw0]
  have hmem : e • logDifferential2 k y ∈ logDifferentialSpan2 k O (Set.range (algebraMap K E)) := by
    have e2 : e • logDifferential2 k y = logDifferential2 k (algebraMap K E a) + logDifferential2 k w - logDifferential2 k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (log_differential_mem_span_of_mem ⟨a, rfl⟩) hdAux) (log_differential_mem_span_of_mem ⟨b, rfl⟩)
  have hValE := valuation_nat_cast_eq_one_of_ne_zero2 (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hValE]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hValE, inv_one])
  have e3 : logDifferential2 k y = (e : E)⁻¹ • (e • logDifferential2 k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [e3]
  exact smul_mem_log_differential_span hinv hmem

end ArithmeticCore.ImportedLogarithmicSpecialAck
