/- Reading edition
Deduces finiteness of solutions to a geometric sum equal to a perfect power by bounding
all four parameters by xⁿ and applying a uniform estimate.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem geometric_sum_params_le_pow {x y n q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : n ≠ 0)
    (hq : q ≠ 0) (h : ∑ i ∈ Finset.range n, x ^ i = y ^ q) :
    x ≤ x ^ n ∧ y ≤ x ^ n ∧ n ≤ x ^ n ∧ q ≤ x ^ n := by
  have hyx : y ^ q < x ^ n := h ▸ Nat.geomSum_lt hx fun k hk => Finset.mem_range.mp hk
  refine ⟨Nat.le_self_pow hn x, (Nat.le_self_pow hq y).trans hyx.le,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx n), ?_⟩
  exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy q)).trans hyx.le

theorem finite_geometric_power_solutions : GeometricSumPowerFiniteOfBound := by
  rintro ⟨K, hK⟩
  have hfin := Set.finite_Iic ⌊(4 * K) ^ 17⌋₊
  refine (hfin.prod <| hfin.prod <| hfin.prod hfin).subset ?_
  rintro ⟨x, y, n, q⟩ ⟨hx, hy, hn, hq, h⟩
  have hN : x ^ n ≤ ⌊(4 * K) ^ 17⌋₊ := Nat.le_floor (by exact_mod_cast hK x y n q hx hy hn hq h)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := geometric_sum_params_le_pow hx hy (by omega) (by omega) h
  exact ⟨h₁.trans hN, h₂.trans hN, h₃.trans hN, h₄.trans hN⟩

end ArithmeticResults
