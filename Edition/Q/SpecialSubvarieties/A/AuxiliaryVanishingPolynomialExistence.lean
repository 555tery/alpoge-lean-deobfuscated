/- Reading edition
Shows that for fixed rank and ratio bounds there is a uniform degree bound D and a nonzero
polynomial whose image under compatible triangular substitutions has zero constant term
whenever the input vanishes to high order.
-/

module
public import Q.SpecialSubvarieties.M.MultiplicitySplittingByWeightedDegree
public import Q.SpecialSubvarieties.T.TiltedFiltrationAndCoprimeCompanion
public import Q.SpecialSubvarieties.E.EliminationStepViaResultants

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

theorem exists_uniform_vanishing_polynomial (l M : ℕ) : ∃ D : ℕ, ∀ {σ α k : Type} [Field k] [Infinite k] {w rk : σ → ℕ}
    {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}, IsEigen w rk T →
    ∀ (P : MvPolynomial σ k) (N s : ℕ), P ≠ 0 → P ∈ supported k {v | rk v < l} → WeightedDegeneration w N P →
      0 < s → N ≤ M * s → ∃ H : MvPolynomial σ k, H ≠ 0 ∧ WeightedDegeneration w D H ∧
        ∀ τ, IsSplitGadget rk τ → CompatibleOppositePairs T τ → WeightedOrderAtLeast w s (τ P) → constantCoeff (τ H) = 0 := by
  induction l generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro σ α k _ _ w rk T _ P N s hP hl _ hs _
    refine ⟨1, one_ne_zero, by rw [← C_1]; exact WeightedDegeneration.C 0 1, fun τ _ _ hVanish45 => ?_⟩
    simp only [Nat.not_lt_zero, Set.ofPred_false, supported_empty] at hl
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hl
    rw [AlgHom.commutes, algebraMap_eq] at hVanish45
    have := hVanish45 0 (by simpa using hP)
    simp at this
    omega
  | succ l ih =>
    obtain ⟨D₁, hD1Spec⟩ := ih (8 * (2 * M + 1) ^ 2)
    refine ⟨2 * M + D₁, ?_⟩
    intro σ α k _ _ w rk T hT P N s hP hl hN hs hM
    obtain ⟨H₀, U, P₁, r, hrBound, hSplitBound2, rfl, hU, hsq⟩ := split w hP hN hs hM
    have hP₁ : P₁ ≠ 0 := right_ne_zero_of_mul hP
    have hN₁ : WeightedDegeneration w N P₁ := hN.of_dvd3 hP (dvd_mul_left P₁ U)
    have hl₁ := supported_of_dvd hl hP (dvd_mul_left P₁ U)
    obtain ⟨Q, hPQ, hQN, hQl, hQ⟩ := exists_rel_prime_companion (t := (s - 1) / 2) hT hP₁ hN₁ hl₁
      fun F a hF ha => by have := hsq F a hF ha; omega
    have hM' : N ≤ 2 * M * (s - (s - 1) / 2) :=
      hM.trans (by rw [mul_assoc, mul_left_comm]; exact Nat.mul_le_mul_left M (by omega))
    obtain ⟨R, N', s', hR, hRadius, hRatio, hs', hN', hParts⟩ :=
      elim hT.weight_pos2 hT.rank_injective hP₁ hPQ hl₁ hQl hN₁ hQN (by omega) hM'
    obtain ⟨H₁, hH₁, hDegreeBound14, hHeightBound20⟩ := hD1Spec hT R N' s' hR hRadius hRatio hs' hN'
    refine ⟨H₀ * H₁, mul_ne_zero hrBound hH₁, hSplitBound2.mul hDegreeBound14, fun τ hτ hc hVanish45 => ?_⟩
    rw [map_mul, map_mul]
    by_cases h0 : constantCoeff (τ H₀) = 0
    · rw [h0, zero_mul]
    have hd := map_dvd constantCoeff (map_dvd τ hU)
    rw [map_pow, map_pow] at hd
    have hWeightedOrder := WeightedOrderAtLeast.of_const_mul_error (by rwa [map_mul] at hVanish45) fun h => h0 <|
      eq_zero_of_pow_eq_zero (by rwa [h, zero_dvd_iff] at hd)
    rw [hHeightBound20 τ hτ hc (hParts τ hτ (hWeightedOrder.mono (Nat.sub_le _ _)) (hQ τ hc s hWeightedOrder)), mul_zero]
end WittAuxiliary
