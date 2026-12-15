/- Reading edition
Assembles reductions showing that an abc-type hypothesis yields a gcd-scaled abc bound.
Hall-type, primitive radical, Szpiro-type and finiteness consequences then follow through
the supplied implications.
-/

module
public import P.Consequences.A.AbcHallAndSzpiroCorollaryStatements

@[expose] public section

namespace ArithmeticResults

open StatementData

private lemma abc_mono_constant {ε K K' : ℝ} (h : AbcInequalityAt ε K) (hK : K ≤ K') : AbcInequalityAt ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma exists_gcdScaled_bound_of_abc (hInt : AbcBoundImpliesGcdScaledBound) (habc : AbcConjecture) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ GcdScaledAbcBound ε K := by
  obtain ⟨K, hK⟩ := habc ε hε
  exact ⟨max K 1, le_max_right _ _, hInt ε _ (abc_mono_constant hK (le_max_left _ _))⟩

theorem abc_implies_hall2 (hInt : AbcBoundImpliesGcdScaledBound) (hApprox : GcdScaledAbcImpliesHallPowerBound)
    (hImpliesBounds : HallPowerBoundsImplyHall) : AbcImpliesHall := by
  intro habc
  refine hImpliesBounds fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_gcdScaled_bound_of_abc hInt habc hε
  exact ⟨K, hApprox ε K hε hε' hK h⟩

theorem abc_implies_primitive_radical_bound2 (hInt : AbcBoundImpliesGcdScaledBound) (hApprox : GcdScaledAbcImpliesRadicalPowerBound)
    (hImpliesBounds : RadicalPowersImplyPrimitiveBound) : AbcImpliesPrimitiveRadicalBound := by
  intro habc
  refine hImpliesBounds fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_gcdScaled_bound_of_abc hInt habc hε
  exact ⟨K, hApprox ε K hε hε' hK h⟩

theorem abc_implies_invariant_bound2 (hInt : AbcBoundImpliesGcdScaledBound) (hBound10 : GcdScaledAbcImpliesRadicalPowerBound)
    (hScale2 : MinimalModelCommonScaleBound) (hApprox : RadicalPowerImpliesInvariantPower) (hImpliesBounds : InvariantPowersImplySzpiroInvariants) : AbcImpliesInvariantBound := by
  intro habc
  refine hImpliesBounds fun ε hε hε' => ?_
  obtain ⟨K, hK, h⟩ := exists_gcdScaled_bound_of_abc hInt habc hε
  exact ⟨K, hApprox ε K hε hε' hK hScale2 (hBound10 ε K hε hε' hK h)⟩

theorem abc_implies_szpiro2 (hRepr2 : AbcImpliesInvariantBound) (hSizeAux5 : InvariantBoundImpliesDiscriminantBound) :
    AbcImpliesSzpiro :=
  fun habc => hSizeAux5 (hRepr2 habc)

theorem abc_implies_bounded_radical_finiteness (hRepr2 : AbcImpliesInvariantBound) (truncatedSupportFiber : InvariantBoundImpliesFiniteness) :
    AbcConjecture → BoundedRadicalInvariantFiniteness :=
  fun habc => truncatedSupportFiber (hRepr2 habc)

end ArithmeticResults
