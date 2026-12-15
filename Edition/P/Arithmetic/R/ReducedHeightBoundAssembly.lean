/- Reading edition
Combines box estimates, quantitative matrix descent, an exceptional height inequality and
explicit bounds at the given point to obtain a reduced height bound.
-/

import P.Arithmetic.H.HeightReductionStatements
import P.Arithmetic.G.GlobalHeightTransferFromExceptionalBound
import P.Arithmetic.A.AsymptoticHeightInequalities

namespace ArithmeticCore.Brody2

open MvPolynomial NumberField Height Module V.Vojta HeightTransfer2

def ConditionalCombinedExplicitBound (G : ℕ → ℕ) (Q : ∀ {M r : ℕ}, ℕ → ImportedHeightTransferSite M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop) : Prop :=
  ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M), g ≤ s → Data2 s B e ![] →
    X.Size2 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ a ≤ G s, X.CombinedExplicitBoundsForm B a 0 X.x

theorem combined_bound_of_many_sections {G G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → ImportedHeightTransferSite M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hL : Lift G G') (exists_uniform_witness_of_dvd_mono : GrowthImpliesSpecialLinear) (unmatched_card_bound_of_mixing : FewSectionsBound G)
    (many : ∀ (g s M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ) (X : ImportedHeightTransferSite M), g ≤ s →
      Data2 s B e ![] → X.Size2 s → (∃ j, aeval X.x (B j) ≠ 0) → 0 < X.n → Q g X B → ∃ v ≤ G^[4] s, HasManyIndependentSections X B v) :
    ConditionalCombinedExplicitBound G' Q := by
  intro g s M r B e X equalityExponent hd hX ne pos hQ
  obtain ⟨v, hWitness, hm⟩ := many g s M r B e X equalityExponent hd hX ne pos hQ
  refine ⟨_, ?_, exists_uniform_witness_of_dvd_mono M r _ v B X hm (unmatched_card_bound_of_mixing s M r B e X hd hX ne)⟩
  have hG := hL.1
  have hM := hd.1
  have hn := X.basis_card_le_coord_count
  have two : s + 2 ≤ G^[1] s := hG.add_two_le_growth s
  have four : 2 * s + 4 ≤ G^[2] s := le_trans (by omega) (hG.val_add_le two two)
  have a : (M + 1) * G s ≤ G^[2] s := hG.val_prod_le_add (le_trans (by omega) two) le_rfl
  have b : 3 ^ X.n ≤ G^[3] s := hG.twice_pow_le (le_trans (by omega) four) (le_trans (by omega) four)
  have c := hG.val_prod_le_add (hG.val_prod_le_add (hG.up a (by norm_num)) hWitness) (hG.up b (by norm_num))
  have d := hG.val_add_le c (hG.up (show 1 ≤ G^[1] s by omega) (by norm_num))
  exact hL.le (hG.val_prod_le_add (hG.up (show 2 ≤ G^[1] s by omega) (by norm_num))
    (hG.twice_pow_le (hG.up (show 2 * M + 3 ≤ G^[2] s by omega) (by norm_num)) d)) (by norm_num)

theorem reduced_height_bound_of_explicit_bounds {G G₁ G' : ℕ → ℕ} {Q : ∀ {M r : ℕ}, ℕ → ImportedHeightTransferSite M → (Fin r → MvPolynomial (Fin (M + 1)) ℤ) → Prop}
    (hG : Good G) (hL : Lift G₁ G') (additionLawsExistIff : Size2.BoxEstimates G) (sectionFamily_exists : HeightTransfer2.QuantitativeMatrixDescent G G₁) (periodBounds_simplify : AsymptoticExceptionalHeightInequality G)
    (hundred_le_lam : ConditionalCombinedExplicitBound G Q) : ReducedHeightBound G' Q := by
  intro g M r B e hd F _ _ y hy ne hyp
  set d := finrank ℚ F
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := sectionFamily_exists (2 * g + d + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : G^[9] s ≤ G' (g + d) := by
    have two : g + d + 2 ≤ G₁^[1] (g + d) := h₁.add_two_le_growth _
    exact b.trans (hL.le (h₁.growth_le_step (le_trans (by omega) (h₁.val_add_le two two))) (by norm_num))
  have hc := count_add_log_discr_nonneg (B := B) (e := e) y
  have hh := logHeight_nonneg y
  have equalityExponent : g ≤ s := by omega
  have ne' : ∃ j, aeval X.x (B j) ≠ 0 := ne.imp fun l hl h => hl (sp _ h)
  have two : s + 2 ≤ G s := hG.add_two_le_growth s
  obtain ⟨m, hm, of_equivalent⟩ : ∃ m ≤ G s, X.CombinedExplicitBoundsForm B m 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.eq_top_of_empty_breakpoints n₀ O hO.1) hO.2.1⟩
    refine hundred_le_lam g s M r B e X equalityExponent ⟨by omega, fun j => ⟨(hd.2.1 j).1, bounded_mono141 equalityExponent (hd.2.1 j).2⟩, (·.elim0)⟩ hX ne' n₀
      (hyp X n₀ sp fun ρ hρ zero => ?_)
    by_contra h
    obtain ⟨H, H₀, H₁, H₂⟩ := additionLawsExistIff.2.2.2.2.2.2.2.2.1 X.independentParameterField4 s _ X.x X.T ρ rfl hX (bounded_mono141 equalityExponent hρ) h
    exact free ⟨H, H₀, bounded_mono141 (hG.up (i := 1) le_rfl (by norm_num)) H₁, H₂ F y sp zero⟩
  have hb : G (G s + d) ≤ G^[3] s := hG.growth_le_step (hG.val_add_le (i := 1) le_rfl (show d ≤ G s by omega))
  have key := (periodBounds_simplify (G s) M r (M + 1) m 0 B e MvPolynomial.X X ⟨by omega,
    fun j => ⟨(hd.2.1 j).1, bounded_mono141 (by omega) (hd.2.1 j).2⟩, fun i => bounded_mono141 (by omega) (bounded_variable2 i)⟩
    (hX.mono (by omega)) hm ne' (by simpa using of_equivalent.has_asymptotic_sections) F y sp).resolve_left
    fun h => free (exceptional_mono (hG.up hb (by norm_num)) h)
  simp only [aeval_X, Nat.cast_zero, zero_add] at key
  have t₁ : G (G s + d) + G (G s + d) ≤ G' (g + d) := (hG.up (hG.val_add_le hb hb) (by norm_num)).trans top
  have t₂ : G s + d + 2 ≤ G (G s + d) := hG.add_two_le_growth _
  have r₁ : 2 * (G (G s + d) : ℝ) ≤ G' (g + d) := by exact_mod_cast (two_mul _).trans_le t₁
  have r₂ : 2 * ((m : ℝ) + 1) ≤ G' (g + d) := by exact_mod_cast (by omega : 2 * (m + 1) ≤ G' (g + d))
  have cellsFromWires : (1 / ((G s : ℕ) + 1) : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ G s + 1))
  change logHeight y ≤ _ at key
  nlinarith [mul_le_mul_of_nonneg_right r₂ hc, mul_le_mul_of_nonneg_right cellsFromWires hc, mul_le_mul_of_nonneg_right cellsFromWires hh]

end ArithmeticCore.Brody2
