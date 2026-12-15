/- Reading edition
Shows that a quadratic bound on shared radical triples forbids long runs of consecutive
integers with matching radicals, giving a uniform bound on such runs.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem false_of_long_radical_agreement {K : ℝ} (hK : MatchingRadicalTripleBoundAt K) {x y : ℕ}
    (hx : 0 < x) (hxy : x < y) (h : ∀ i ≤ ⌈K ^ 2⌉₊ + 2, abcRadical (x + i) = abcRadical (y + i)) :
    False := by
  have hy := hK (x + ⌈K ^ 2⌉₊) (y + ⌈K ^ 2⌉₊) (by omega) (by omega) fun i hi => by
    rw [add_assoc, add_assoc]
    exact h _ (by omega)
  have hceil := Nat.le_ceil (K ^ 2)
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hx.trans hxy
  push_cast at hy
  linarith

theorem radical_agreement_run_bounded : RadicalBlockUniquenessOfTripleBound := by
  rintro ⟨K, hK⟩
  refine ⟨⌈K ^ 2⌉₊ + 2, fun x y hx hy h => ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (false_of_long_radical_agreement hK hx hlt h).elim
  · rfl
  · exact (false_of_long_radical_agreement hK hy hgt fun i hi => (h i hi).symm).elim

end ArithmeticResults
