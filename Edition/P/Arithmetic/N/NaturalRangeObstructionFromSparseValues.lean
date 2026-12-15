/- Reading edition
Combines a lower bounded value classification with a missing natural number criterion to
rule out the prescribed natural number range.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

theorem natural_range_obstruction : NaturalRangeAssembly := by
  intro hVSub2 hExistsOutsideRange f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := hExistsOutsideRange f (hVSub2 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end ArithmeticCore.Deduction2.BinaryValues2
