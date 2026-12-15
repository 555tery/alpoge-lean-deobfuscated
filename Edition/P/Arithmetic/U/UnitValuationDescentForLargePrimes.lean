/- Reading edition
Derives unit valuations for factors of 6p, descends unit valuations through number field
extensions, and supplies numerical estimates for the large prime argument.
-/

module
public import P.Arithmetic.L.LocalWeightsAndRadicalReduction
public import P.Consequences.H.HeightInvarianceAndRootBound

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open StatementData ArithmeticResults IsDedekindDomain NumberField Real Module
open scoped Classical

namespace LargePrimeLocalBound

private lemma valuation_nat_cast_le_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_p_eq_one_of_six_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have h6 := valuation_nat_cast_le_one v 6
  have hp := valuation_nat_cast_le_one v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' h6 le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma valuation_six_eq_one_of_six_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have h6 := valuation_nat_cast_le_one v 6
  have hp := valuation_nat_cast_le_one v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using h6) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma valuation_nat_unit_of_lies_over {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hWitness : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← hWitness, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def twoPow5 (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_two_pow_of_five_le (m : ℕ) (h : 5 ≤ m) : 20 ≤ twoPow5 m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_of_huge_prime_threshold_le {p : ℕ} (hp : hugePrimeThreshold ≤ p) : 20 ≤ p :=
  (twenty_le_two_pow_of_five_le (2 ^ 160) (by norm_num)).trans hp

private lemma order_eq_zero_of_valuation_eq_one2 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : projectiveVanishingOrder v x = 0 := by
  simp [projectiveVanishingOrder, h]

end LargePrimeLocalBound

open LargePrimeLocalBound in
theorem large_prime_local_bound_of_inputs : LargePrimeLocalBound := by
  intro hExpansionInput2 hOrderBound3 hZetaExists2 hAlg hWeightStep hSplitData hTAction hNO F _ _ W p hΔ hp hPhiAux2 hdeg hN
  have := Fact.mk hp
  have hPow20 : 20 ≤ p := twenty_le_of_huge_prime_threshold_le hPhiAux2
  obtain ⟨hUpperEstimate, hDivEq2⟩ := hNO F W p hΔ hp hPow20 hN
  rcases hTAction F W p hΔ hp hPhiAux2 hdeg hN with hUpper | hVal2
  · exact Or.inl hUpper
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have hKTen : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have hAlgK : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ projectiveVanishingOrder v (jInv2 W) → (3 : ℤ) ∣ projectiveVanishingOrder v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨hKTen h2, fun v hWitness hj => hDivEq2 (by omega) v (by simpa using hWitness) hj⟩
  refine hSplitData F W p k hΔ (by omega) hAlgK hUpperEstimate ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, hLow4, hInd2⟩ := hVal2
  set j := algebraMap F L (jInv2 W) with hjInvDef
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with hPhiEq4
  have hDeltaMapNe : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ hDeltaMapNe)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w hWitness h6 => hZetaExists2 F L p hcyc v w hWitness (valuation_p_eq_one_of_six_mul v p h6)
  have hjSpec : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [hjInvDef, jInv2, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have hValEq : ∀ w, 3 * min 0 (projectiveVanishingOrder w j) - 144 * projectiveVanishingOrder w (p : L) +
      (localOrderWeight (6 * p) k j w : ℤ) ≤ projectiveVanishingOrder w φ := by
    intro w
    by_cases hg : localOrderWeight (6 * p) k j w = 0
    · simpa [hg] using hLow4 w
    unfold localOrderWeight at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨hSixP, hj0⟩ := hc
      have hAux3 : projectiveVanishingOrder w (p : L) = 0 := order_eq_zero_of_valuation_eq_one2 w _
          (valuation_p_eq_one_of_six_mul w p hSixP)
      have hMin2 : min 0 (projectiveVanishingOrder w j) = 0 := min_eq_left hj0
      have hPhiNonneg : 0 ≤ projectiveVanishingOrder w φ := by simpa [hMin2, hAux3] using hLow4 w
      have hWeightAux2 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ projectiveVanishingOrder w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨hKTen h2, ?_⟩
        obtain ⟨v, hWitness⟩ := (hAlg F L).1 w
        have hValSixP : v.valuation F ((6 * p : ℕ) : F) = 1 := valuation_nat_unit_of_lies_over v w hWitness _ hSixP
        have he := hunr v w hWitness hValSixP
        have hjNe : 0 ≤ projectiveVanishingOrder v (jInv2 W) := by
          have := (hAlg F L).2 v w (jInv2 W) hWitness
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have hValDiscNe := (hAlg F L).2 v w W.Δ hWitness
        rw [he, Nat.cast_one, one_mul] at hValDiscNe
        rw [hValDiscNe]
        exact hDivEq2 (by omega) v (by simpa using hValSixP) hjNe
      have := hOrderBound3 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel hDeltaMapNe hy
        (valuation_six_eq_one_of_six_mul w p hSixP) (hjSpec ▸ hj0) hWeightAux2 hPhiNonneg
      rw [hMin2, hAux3, hjSpec]
      simpa using this
    · simp at hg
  have hDerivedEstimate := hExpansionInput2 L φ j p (localOrderWeight (6 * p) k j) hφ (by omega) hValEq hInd2
  have hdesc := hWeightStep F L (jInv2 W) (6 * p) k hunr
  rw [hjInvDef, height_algebraMap_eq] at hDerivedEstimate
  exact le_trans hdesc hDerivedEstimate

end ArithmeticCore.ExtendedVars.RationalPlaces
