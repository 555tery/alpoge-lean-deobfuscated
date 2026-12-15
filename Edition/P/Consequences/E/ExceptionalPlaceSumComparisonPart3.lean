/- Reading edition
Relates valuations to vanishing orders and bounds weighted counts of small zero and
bounded pole places of one j-value by a truncated pair sum plus deep pole places.
-/

module
public import P.Consequences.J.JRadicalAndExceptionalPlaceBoundsPart3
public import P.Consequences.T.TruncatedJPrimeBoundsFromThousand

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem exists_int_valuation_eq_exp (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ∃ a : ℤ, v.valuation F x = WithZero.exp a ∧ projectiveVanishingOrder v x = -a :=
  ⟨WithZero.log (v.valuation F x), (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm, rfl⟩

private theorem projectiveVanishingOrder_support_finite (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset fun v hWitness => ?_
  obtain ⟨a, ha, ho⟩ := exists_int_valuation_eq_exp v hx
  have ha0 : a ≠ 0 := by
    rw [Set.mem_ofPred_eq, ho] at hWitness
    omega
  rcases lt_or_gt_of_ne ha0 with h | h
  · refine Or.inr (show 1 < v.valuation F x⁻¹ from ?_)
    rw [map_inv₀, ha, ← WithZero.exp_neg, WithZero.one_lt_exp_iff]
    omega
  · refine Or.inl (show 1 < v.valuation F x from ?_)
    rw [ha, WithZero.one_lt_exp_iff]
    exact h

private theorem projectiveVanishingOrder_nonneg_iff (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    0 ≤ projectiveVanishingOrder v x ↔ v.valuation F x ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  obtain ⟨a, ha, ho⟩ := exists_int_valuation_eq_exp v hx
  rw [ho, ha, WithZero.exp_le_one_iff]
  omega

private theorem order_j_nonneg_of_sub_pos (v : HeightOneSpectrum (𝓞 F)) {j : F}
    (h : 0 < projectiveVanishingOrder v (j - 1728)) : 0 ≤ projectiveVanishingOrder v j := by
  rw [projectiveVanishingOrder_nonneg_iff]
  have h1 := (projectiveVanishingOrder_nonneg_iff v (j - 1728)).1 h.le
  have h2 : v.valuation F (algebraMap (𝓞 F) F 1728) ≤ 1 := v.valuation_le_one _
  rw [map_ofNat] at h2
  calc v.valuation F j = v.valuation F ((j - 1728) + 1728) := by rw [sub_add_cancel]
    _ ≤ max (v.valuation F (j - 1728)) (v.valuation F 1728) := Valuation.map_add _ _ _
    _ ≤ 1 := max_le h1 h2

private theorem projectiveVanishingOrder_natCast_eq_zero (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : projectiveVanishingOrder v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F n) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact h
  rw [map_natCast] at h1
  simp [projectiveVanishingOrder, h1]

private theorem order_ne_zero_of_exceptional {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : IsExceptionalJOrder v j) : projectiveVanishingOrder v j ≠ 0 ∨ projectiveVanishingOrder v (j - 1728) ≠ 0 := by
  rcases h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h.ne
  · exact Or.inl h.ne'
  · exact Or.inr h.ne'

private theorem finsum_le_of_subset {α : Type*} {s t : Set α} (g : α → ℝ) (hg : ∀ v, 0 ≤ g v)
    (ht : t.Finite) (hst : s ⊆ t) :
    ∑ᶠ v ∈ s, g v ≤ ∑ᶠ v ∈ t, g v := by
  rw [← Set.union_sdiff_cancel hst, finsum_mem_union Set.disjoint_sdiff_right (ht.subset hst)
    (ht.subset Set.sdiff_subset)]
  exact le_add_of_nonneg_right (finsum_nonneg fun v => finsum_nonneg fun _ => hg v)

theorem special_places_le_pair_sum (j₁ j₂ : F) (p M : ℕ) (hM : 1 ≤ M) :
    normalizedLogNormSum3 (exceptionalJZeroPlacesAwayFrom (6 * p) j₁) + normalizedLogNormSum3 (smallPolePlacesAwayFrom (6 * p) M j₁) ≤
      truncatedPairJPrimeSum M p j₁ j₂ +
        normalizedLogNormSum3 {v : HeightOneSpectrum (𝓞 F) | projectiveVanishingOrder v j₂ ≤ -(M : ℤ)} := by
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hg : ∀ v, 0 ≤ g v := fun v => log_natCast_nonneg _
  set A := exceptionalJZeroPlacesAwayFrom (6 * p) j₁
  set B := smallPolePlacesAwayFrom (6 * p) M j₁
  set S₁ : Set (HeightOneSpectrum (𝓞 F)) := {v | projectiveVanishingOrder v (6 * p : F) = 0 ∧
    -(M : ℤ) < projectiveVanishingOrder v j₁ ∧ -(M : ℤ) < projectiveVanishingOrder v j₂ ∧ (IsExceptionalJOrder v j₁ ∨
        IsExceptionalJOrder v j₂)}
  set S₂ : Set (HeightOneSpectrum (𝓞 F)) := {v | projectiveVanishingOrder v j₂ ≤ -(M : ℤ)} with mem_iff2
  have hS₂ : S₂.Finite := (projectiveVanishingOrder_support_finite j₂).subset fun v hWitness => by
    simp only [mem_iff2, Set.mem_ofPred_eq] at hWitness ⊢
    omega
  have hS₁ : S₁.Finite := by
    refine (((projectiveVanishingOrder_support_finite j₁).union (projectiveVanishingOrder_support_finite (j₁ - 1728))).union
      ((projectiveVanishingOrder_support_finite j₂).union (projectiveVanishingOrder_support_finite (j₂ -
          1728)))).subset fun v hWitness => ?_
    rcases hWitness.2.2.2 with h | h
    · exact Or.inl (order_ne_zero_of_exceptional h)
    · exact Or.inr (order_ne_zero_of_exceptional h)
  have hprime : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      projectiveVanishingOrder v (6 * p : F) = 0 := fun v h => by
    have h1 := projectiveVanishingOrder_natCast_eq_zero v h
    push_cast at h1
    exact h1
  have hsplit : ∀ v : HeightOneSpectrum (𝓞 F), ((6 * p : ℕ) : 𝓞 F) ∉ v.asIdeal →
      -(M : ℤ) < projectiveVanishingOrder v j₁ → IsExceptionalJOrder v j₁ → v ∈ S₁ ∪ S₂ :=
          fun v hn hlt homogeneous_eq_span_variable_pow => by
    by_cases h₂ : -(M : ℤ) < projectiveVanishingOrder v j₂
    · exact Or.inl ⟨hprime v hn, hlt, h₂, Or.inl homogeneous_eq_span_variable_pow⟩
    · exact Or.inr (show projectiveVanishingOrder v j₂ ≤ -(M : ℤ) by omega)
  have hjOneOrderNonneg : ∀ v ∈ A, 0 ≤ projectiveVanishingOrder v j₁ := fun v hWitness => by
    rcases hWitness.2 with h | h | h
    · omega
    · omega
    · exact order_j_nonneg_of_sub_pos v (by omega)
  have hsub : A ∪ B ⊆ S₁ ∪ S₂ := by
    rintro v (hWitness | hWitness)
    · refine hsplit v hWitness.1 (by have := hjOneOrderNonneg v hWitness; omega) ?_
      rcases hWitness.2 with h | h | h
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inl ⟨by omega, by rw [h]; decide⟩)
      · exact Or.inr (Or.inr ⟨by omega, by rw [h]; decide⟩)
    · obtain ⟨hn, h0, hlt⟩ := hWitness
      exact hsplit v hn (by omega) (Or.inl (by omega))
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro v hvAux7 hBMem
    have := hjOneOrderNonneg v hvAux7
    have := hBMem.2.1
    omega
  have hfin : (S₁ ∪ S₂).Finite := hS₁.union hS₂
  have hA : A.Finite := hfin.subset (Set.subset_union_left.trans hsub)
  have hB : B.Finite := hfin.subset (Set.subset_union_right.trans hsub)
  unfold normalizedLogNormSum3 truncatedPairJPrimeSum
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change (∑ᶠ v ∈ A, g v) + ∑ᶠ v ∈ B, g v ≤ (∑ᶠ v ∈ S₁, g v) + ∑ᶠ v ∈ S₂, g v
  rw [← finsum_mem_union hdisj hA hB, ← finsum_mem_union_inter hS₁ hS₂]
  refine (finsum_le_of_subset g hg hfin hsub).trans (le_add_of_nonneg_right ?_)
  exact finsum_nonneg fun v => finsum_nonneg fun _ => hg v

theorem truncatedPairJPrimeSum_comm (M p : ℕ) (j₁ j₂ : F) :
    truncatedPairJPrimeSum M p j₁ j₂ = truncatedPairJPrimeSum M p j₂ j₁ := by
  unfold truncatedPairJPrimeSum
  congr 1
  refine finsum_congr fun v => ?_
  have h : (projectiveVanishingOrder v (6 * p : F) = 0 ∧ -(M : ℤ) < projectiveVanishingOrder v j₁ ∧
      -(M : ℤ) < projectiveVanishingOrder v j₂ ∧
      (IsExceptionalJOrder v j₁ ∨ IsExceptionalJOrder v j₂)) ↔ (projectiveVanishingOrder v (6 * p : F) = 0 ∧
      -(M : ℤ) < projectiveVanishingOrder v j₂ ∧ -(M : ℤ) < projectiveVanishingOrder v j₁ ∧ (IsExceptionalJOrder v j₂ ∨
          IsExceptionalJOrder v j₁)) := by
    constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨a, c, b, d.symm⟩
  rw [h]

end ArithmeticResults
