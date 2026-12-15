/- Reading edition
Shows a nonzero number field element has valuation one at almost all primes, where its
normalized log absolute value vanishes, giving finite support for suitably bounded local
functions.
-/

module

public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

public section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

variable {g : ℕ}

private theorem finite_set_of_valuation_ne_one2 {L : Type} [Field L] [NumberField L] {c : L}
    (hc : c ≠ 0) : {w : HeightOneSpectrum (𝓞 L) | w.valuation L c ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) c).union
    (HeightOneSpectrum.Support.finite (𝓞 L) c⁻¹)).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne hw with h | h
  · exact Or.inr (one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 hc, h⟩)
  · exact Or.inl h

private theorem normalizedLogAbs_eq_zero_of_val_one {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {c : L} (h : w.valuation L c = 1) :
    normalizedLogAbs2 w w c = 0 := by
  simp [normalizedLogAbs2, placeOrder2, h]

theorem finite_support_of_log_bounds : finiteSupportOfFinLogNormBounds (g := g) := by
  intro L K _ _ _ _ m ⟨c, hc, hbound⟩ hKappaBound
  refine ((finite_set_of_valuation_ne_one2 hc).union (Filter.eventually_cofinite.1 hKappaBound)).subset ?_
  intro w hw
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hle := hbound w
  rw [normalizedLogAbs_eq_zero_of_val_one h.1, EReal.coe_zero] at hle
  exact hw (le_antisymm hle h.2)

end ArithmeticCore.AbelianHeights2
