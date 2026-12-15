/- Reading edition
Combines Kodaira case estimates to bound discriminant divisibility at two and three and
obtains a component-dependent auxiliary bound for Tate forms outside type I.
-/

module
public import P.Consequences.T.TateDiscriminantAndConductorStatements
public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private theorem padic_pow_dvd_iff_le_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem padic_val_two_1728 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem padic_val_three_1728 : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem tate_discriminant_bound_two (h₁ : TwoTypeIIIVIVStarBounds) (h₂ : TwoTypeIIIAndIIIStarBounds) (h₃ :
    TwoTypeIZeroStarAndIIStarBounds)
    (h₄ : TwoOddTypeIStarBounds) (h₅ : TwoPositiveEvenTypeIStarBounds) {κ : KodairaSymbol2}
    (hκ : ∀ n, κ ≠ .importedTypeI n) : TateDiscriminantOrderLt 2 κ (κ.componentCount2 + 8) := by
  cases κ with
  | importedTypeI n => exact absurd rfl (hκ n)
  | importedTypeII => exact h₁.1
  | importedTypeIII => exact h₂.1
  | importedTypeIV => exact h₁.2.1
  | importedTypeIStar n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | importedTypeIVStar => exact h₁.2.2
  | importedTypeIIIStar => exact h₂.2
  | importedTypeIIStar => exact h₃.2

theorem tate_discriminant_bound_three (h₁ : ThreeUnstarredDiscriminantBounds) (h₂ : ThreeExceptionalStarBounds)
    (h₃ : ThreeTypeIStarBounds)
    {κ : KodairaSymbol2} (hκ : ∀ n, κ ≠ .importedTypeI n) :
    TateDiscriminantOrderLt 3 κ (κ.componentCount2 + 5) := by
  cases κ with
  | importedTypeI n => exact absurd rfl (hκ n)
  | importedTypeII => exact h₁.1
  | importedTypeIII => exact h₁.2.1
  | importedTypeIV => exact h₁.2.2
  | importedTypeIStar n => exact h₃ n
  | importedTypeIVStar => exact h₂.1
  | importedTypeIIIStar => exact h₂.2.1
  | importedTypeIIStar => exact h₂.2.2

theorem combine_small_prime_discriminant_bounds (hTate : NonTypeITateDivisibility) (hAdmissible2 : LargePrimeTateInvariantFormulas)
    (hTwoBound : ∀ κ : KodairaSymbol2, (∀ n, κ ≠ .importedTypeI n) → TateDiscriminantOrderLt 2 κ (κ.componentCount2 + 8))
    (hThreeBound3 : ∀ κ : KodairaSymbol2, (∀ n, κ ≠ .importedTypeI n) →
      TateDiscriminantOrderLt 3 κ (κ.componentCount2 + 5)) : AdditiveDiscValuationBound := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := hTate p W κ hW hκ
  refine ⟨hc, (padic_pow_dvd_iff_le_valuation hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (padic_pow_dvd_iff_le_valuation hΔ _).2 (hTwoBound κ hκ W hW)
    rw [padic_val_two_1728]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (padic_pow_dvd_iff_le_valuation hΔ _).2 (hThreeBound3 κ hκ W hW)
    rw [padic_val_three_1728]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (hAdmissible2 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem exists_tate_index_lt_component_count (h₁ : TypesIIIIIIVCoverBounds) (h₂ : ExceptionalStarCoverBounds)
    (h₃ : TypeIZeroStarCoverBound)
    (h₄ : OddTypeIStarCoverBound) (h₅ : PositiveEvenTypeIStarCoverBound) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : KodairaSymbol2} (ho : HasCoefficientOrders2 W 1 1 1 1 1)
    (hW : IsTateForm2 W κ) (hκ : ∀ n, κ ≠ .importedTypeI n) :
    ∃ m, HasWeightedReductionCover W m ∧ m + 1 ≤ min 4 κ.componentCount2 := by
  cases κ with
  | importedTypeI n => exact absurd rfl (hκ n)
  | importedTypeII => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | importedTypeIII => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | importedTypeIV => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | importedTypeIStar n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [KodairaSymbol2.componentCount2])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | importedTypeIVStar => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | importedTypeIIIStar => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | importedTypeIIStar => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem combine_tate_index_cases (hInput2 : NonTypeINormalization) (hErrorCard : SumLandsInNonsingular → LocalIndexBoundOfCover)
    (h₁ : TypesIIIIIIVCoverBounds) (h₂ : ExceptionalStarCoverBounds) (h₃ : TypeIZeroStarCoverBound) (h₄ : OddTypeIStarCoverBound)
    (h₅ : PositiveEvenTypeIStarCoverBound) : additiveTamagawaReduction := by
  intro hFinal19 hHeightBound15 p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := hInput2 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := exists_tate_index_lt_component_count h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := hErrorCard hHeightBound15 p (C • W) m ho hm
  rw [hFinal19 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem combine_zero_and_positive_type_i_cases (hGrowth9 : GoodReductionIndexOne) (hDistBound9 : MultiplicativeNormalization)
    (hCount4 : TruncatedXAdditionLaw → MultiplicativeIndexBound) : multiplicativeTamagawaReduction := by
  intro hFinal19 hReduce9 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [hGrowth9 p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := hDistBound9 p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := hCount4 hReduce9 p (C • W) hC
  rw [hFinal19 p W C] at h
  have hWitness : ¬ n + 1 ≤ (C • W).b₈.valuation := fun hWitness =>
    hn' (((padic_pow_dvd_iff_le_valuation hC.2.2.2.2 _).2 hWitness).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end ArithmeticResults
