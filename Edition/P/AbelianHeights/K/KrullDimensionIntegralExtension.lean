/- Reading edition
Proves that an injective integral ring extension preserves Krull dimension. The proof uses
faithfulness, going up, and incomparability to compare chains of primes.
-/

module
public import P.AbelianHeights.K.KrullDimensionStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.Growth4

theorem krull_dim_eq_of_integral_injective : IntegralExtensionKrullDim := by
  intro S R _ _ _ hinj _
  have : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).mpr hinj
  refine le_antisymm (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap S R))
    fun p q hpq ↦ Ideal.IsIntegral.under_lt_under (R := S) hpq) (iSup_le fun l ↦ ?_)
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective S R l.head
  have : P.asIdeal.LiesOver l.head.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hP.symm⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  exact hL ▸ Order.LTSeries.length_le_krullDim L

end ArithmeticCore.AbelianHeights2.Growth4
