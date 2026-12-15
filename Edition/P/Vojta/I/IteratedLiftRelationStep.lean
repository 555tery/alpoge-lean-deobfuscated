/- Reading edition
Combines wide, algebraic, short and specialization statements under an iterated lift,
assembling denominators, numerators and size hypotheses into the next quantitative
statement.
-/

import P.Vojta.E.EffectiveHeightTransferStatements
import P.Vojta.S.SmallRelationAssembly

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open ArithmeticCore.V.QuotientClosure ArithmeticCore.V.Vojta.TransferCertificate.MonomialConstruction

theorem iterated_lift_relation_step : vanishingToModularRelation := by
  intro hIndependent2 G G' hJump wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g
    r₁ hn hsize hden hnum hr₁
  classical
  have hG : Good G := hJump.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with hrDef
  have hgAux : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hr : 1 ≤ g * r := by
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hrDef, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g : (0 : ℝ) ≤ g)
    linarith
  let _ : Fintype (HomogeneousIndex σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (HomogeneousIndex σ κ) with hm
  have hMaxBound2 : m ≤ (κ + 1) ^ Fintype.card σ := card_fixed_degree_le σ κ
  set c₀ := (algebra d g n k a a' κ E hn).choose with hc₀
  have hcZeroLe2 : c₀ ≤ G (d + g + n + k + a + a' + κ + E) :=
    (algebra d g n k a a' κ E hn).choose_spec.1
  set natSmulCancels : ℕ := G (d + m) with hShortLe2
  have hUpperBound3 : (short d (HomogeneousIndex σ κ)).choose ≤ natSmulCancels :=
    (short d (HomogeneousIndex σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + natSmulCancels + 2 with hMonic10
  set stepBound : ℕ := G g * (k + 1) + 2 * d with hPrimePowLe
  set T : ℕ := k + a * k + (d + 1 + E) * stepBound + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * g * (4 * W₀ * d * g + 1) ^ j with hΓ
  have hGammaGrowth : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    geometric_sum_growth_bound A W₀ d g hr
  set gammaSum : ℕ := ∑ j ∈ Finset.range d, Γ j with hGammaBound6
  set K₁ : ℕ := k + d * (2 * stepBound + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + a + a' + κ + E + gammaSum) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + gammaSum + N₂ + K₁ with hk'
  have hkPos2 : 0 < k' := by omega
  set ρ' := (wide d (AuxiliaryRelationVar α β (HomogeneousIndex σ κ))
    (β ⊕ Bool ⊕ (HomogeneousIndex σ κ) × (HomogeneousIndex σ κ)) n (d + 1) k' hn hkPos2).choose with hRhoBound2
  have hWide := (wide d (AuxiliaryRelationVar α β (HomogeneousIndex σ κ))
    (β ⊕ Bool ⊕ (HomogeneousIndex σ κ) × (HomogeneousIndex σ κ)) n (d + 1) k' hn hkPos2).choose_spec.1
  set X : ℕ := d + Fintype.card (AuxiliaryRelationVar α β (HomogeneousIndex σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (HomogeneousIndex σ κ) × (HomogeneousIndex σ κ)) + n +
    (d + 1) + k' with hX
  set R : ℕ := 4 * g * (natSmulCancels + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X with hR
  have hRG : R ≤ G' g := by
    have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun x h => h
    have hdNonneg := h0 d (by omega)
    have hnNonneg := h0 n (by omega)
    have hkReal := h0 k (by omega)
    have ha0 := h0 a (by omega)
    have haPrime := h0 a' (by omega)
    have hKappaPos := h0 κ (by omega)
    have hENonneg := h0 E (by omega)
    have hα0 := h0 (Fintype.card α) (by omega)
    have hBeta := h0 (Fintype.card β) (by omega)
    have hSigma := h0 (Fintype.card σ) (by omega)
    have h1 := le_growth_iterate hG 1 g
    have h2 := le_growth_iterate hG 2 g
    have h4 := le_growth_iterate hG 4 g
    have hAuxBound := le_growth_iterate hG 8 g
    have hCubeLe : m ≤ G^[3] g := hMaxBound2.trans (twice_pow_le hG (val_add_le hG hKappaPos h1) hSigma)
    have hCancelBound : natSmulCancels ≤ G^[5] g := growth_le_step hG (le_iterate_of_le_of_le5 hG (val_add_le hG hdNonneg hCubeLe) le_rfl)
    have hN2Bound : N₂ ≤ G^[3] g := growth_le_step hG (val_add_le hG (h0 g le_rfl) h1)
    have hcZeroLeIter : c₀ ≤ G^[2] g :=
      hcZeroLe2.trans (growth_le_step hG (le_iterate_of_le_of_le5 hG (val_add_le hG (h0 g le_rfl) (h0 g le_rfl))
        le_rfl |>.trans' (by omega)))
    have hW0Bound : W₀ ≤ G^[7] g := val_add_le hG (val_add_le hG (val_prod_le_add hG hKappaPos hkReal) hCancelBound) h2 |>.trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hTermBound5 : stepBound ≤ G^[4] g := (val_add_le hG (val_prod_le_add hG (growth_le_step hG (h0 g le_rfl))
      (val_add_le hG hkReal h1)) (val_prod_le_add hG h2 hdNonneg)).trans (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hT9 : T ≤ G^[9] g := (val_add_le hG (val_add_le hG (val_add_le hG hkReal (val_prod_le_add hG ha0 hkReal))
      (val_prod_le_add hG (val_add_le hG (val_add_le hG hdNonneg h1) hENonneg) hTermBound5)) (val_prod_le_add hG h2 hW0Bound)).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hSecondBound12 : A ≤ G^[13] g := (val_add_le hG (val_add_le hG (val_add_le hG (val_prod_le_add hG hcZeroLeIter hT9) h1)
      (val_prod_le_add hG haPrime hW0Bound)) (val_prod_le_add hG (val_prod_le_add hG hdNonneg haPrime) hW0Bound)).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hProductAddOneBound : 4 * W₀ * d * g + 1 ≤ G^[11] g := (val_add_le hG (val_prod_le_add hG (val_prod_le_add hG
      (val_prod_le_add hG h4 hW0Bound) hdNonneg) (h0 g le_rfl)) h1).trans (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hGammaBound6 : gammaSum ≤ G^[17] g := by
      have hle : gammaSum ≤ d * (4 * A * g * (4 * W₀ * d * g + 1) ^ d) := by
        refine (Finset.sum_le_card_nsmul (Finset.range d) Γ (4 * A * g * (4 * W₀ * d * g + 1) ^ d)
          fun j hj => ?_).trans_eq (by rw [Finset.card_range, smul_eq_mul])
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (Finset.mem_range.mp hj).le)
      exact hle.trans ((val_prod_le_add hG hdNonneg (val_prod_le_add hG (val_prod_le_add hG (val_prod_le_add hG h4 hSecondBound12) (h0 g le_rfl))
        (twice_pow_le hG hProductAddOneBound hdNonneg))).trans (iterate_le_iterate_of_le24 hG (by norm_num) g))
    have hk0Bound : k₀ ≤ G^[19] g := growth_le_step hG ((val_add_le hG (le_iterate_of_le_of_le5 hG
      (val_add_le hG (h0 g le_rfl) (h0 g le_rfl)) (by norm_num : 1 ≤ 1) |>.trans' (by omega)) hGammaBound6).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g))
    have hKOneBound : K₁ ≤ G^[12] g := (val_add_le hG hkReal (val_prod_le_add hG hdNonneg (val_add_le hG (val_add_le hG (val_add_le hG
      (val_prod_le_add hG h2 hTermBound5) hW0Bound) (val_prod_le_add hG hCubeLe hW0Bound)) (factorial_le_growth hG hCubeLe)))).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hkPrimeBound : k' ≤ G^[25] g := (val_add_le hG (val_add_le hG (val_add_le hG (val_add_le hG (val_add_le hG
      (val_add_le hG hk0Bound hkReal) h2) hT9) hGammaBound6) hN2Bound) hKOneBound).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hOneLeCard2 : Fintype.card (AuxiliaryRelationVar α β (HomogeneousIndex σ κ)) ≤ G^[8] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      exact (val_add_le hG (val_add_le hG hα0 hBeta) (val_add_le hG h4 (val_add_le hG hCubeLe
        (val_prod_le_add hG hCubeLe (val_prod_le_add hG hCubeLe h2))))).trans (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hCardSum2 : Fintype.card (β ⊕ Bool ⊕ (HomogeneousIndex σ κ) ×
        (HomogeneousIndex σ κ)) ≤ G^[6] g := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
      exact (val_add_le hG hBeta (val_add_le hG h2 (val_prod_le_add hG hCubeLe hCubeLe))).trans
        (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hXBound3 : X ≤ G^[30] g := (val_add_le hG (val_add_le hG (val_add_le hG (val_add_le hG (val_add_le hG hdNonneg
      hOneLeCard2) hCardSum2) hnNonneg) (val_add_le hG hdNonneg h1)) hkPrimeBound).trans (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hR : R ≤ G^[40] g := (val_add_le hG (val_add_le hG (val_prod_le_add hG (val_prod_le_add hG h4 (h0 g le_rfl))
      (val_add_le hG hCancelBound h1)) (val_add_le hG (val_prod_le_add hG (val_prod_le_add hG hAuxBound hENonneg) (twice_pow_le hG hdNonneg h2)) h1))
      (val_prod_le_add hG (val_add_le hG hN2Bound h1) (growth_le_step hG hXBound3))).trans
      (iterate_le_iterate_of_le24 hG (by norm_num) g)
    have hj := hJump.2 g
    rw [Function.iterate_one] at hj
    exact hR.trans ((iterate_le_jump hG (by norm_num) g).trans hj)
  have hPos2 : (0 : ℝ) < R := by positivity
  have hRadius : (R : ℝ) = 4 * g * (natSmulCancels + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * G X := by
    rw [hR]
    push_cast
    ring
  have hRhoPrimePos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWide) (Nat.cast_nonneg _)
  set ρ : ℝ := 1 / R with hρ
  have hRhoPos : 0 < ρ := by positivity
  have hR₁ : (0 : ℝ) ≤ 4 * g * (natSmulCancels + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have hEstimate10 : (0 : ℝ) ≤ (N₂ + 1) * G X := by positivity
  have hRhoLeOne : ρ ≤ 1 := by
    rw [hρ, div_le_one hPos2, hRadius]
    linarith
  have hRFour : (4 * g * (natSmulCancels + 1) : ℝ) ≤ R := by
    rw [hRadius]
    linarith
  have hRhoLeRDiv : ρ ≤ r / (4 * (natSmulCancels + 1)) := by
    rw [hρ, div_le_div_iff₀ hPos2 (by positivity), one_mul]
    have h1 : r * (4 * g * (natSmulCancels + 1)) ≤ r * R := mul_le_mul_of_nonneg_left hRFour hr0.le
    have h2 := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 4 * (natSmulCancels + 1))
    linarith
  have hRhoLeInv : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hRadius]
    linarith
  have hRhoLeRhoPrimeDiv : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hPos2 (by positivity), one_mul]
    have h1 : ((N₂ + 1) * G X : ℝ) ≤ R := by
      rw [hRadius]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hRhoPrimePos.le
    have h3 := mul_le_mul_of_nonneg_left hWide (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, small_relation_of_components hIndependent2 hG wide algebra short bound den num e u hn hg1
    (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) hUpperBound3 hMonic10 hPrimePowLe hT hA hGammaGrowth hK₁ le_rfl
    hkPos2 hRhoPos hRhoLeOne hRhoLeRDiv hRhoLeInv hRhoLeRhoPrimeDiv⟩
  rw [hρ, mul_one_div, le_div_iff₀ hPos2, one_mul]
  exact_mod_cast hRG

end ArithmeticCore.V.Vojta.TransferCertificate
