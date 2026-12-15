/- Reading edition
Derives both directions of an equivalence between uniform estimates by transferring the
constant supplied for each positive ε.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

theorem uniform_bounds_equiv_of_radical : AbcEquivalenceOfRadicalCompatibility := by
  intro hMemRadical
  refine ⟨fun H ε hε => ?_, fun H ε hε => ?_⟩
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hc hab => ?_⟩
    rw [← hMemRadical]
    exact hK a b c ha hb hab hc
  · obtain ⟨K, hK⟩ := H ε hε
    refine ⟨K, fun a b c ha hb hab hc => ?_⟩
    rw [hMemRadical]
    exact hK a b c ha hb hc hab

end ArithmeticResults
