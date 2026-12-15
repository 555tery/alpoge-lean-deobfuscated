/- Reading edition
Proves that for any nonzero element of a finite field extension and any valuation subring,
some positive power has the same valuation as a ratio of nonzero elements from the base
field.
-/

import P.Arithmetic.L.LogDerivativeUnitSublattice

open KaehlerDifferential

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_pow_valuation_ratio_of_base {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] (O : ValuationSubring E)
    {y : E} (hy : y ≠ 0) : ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
      O.valuation (algebraMap K E b * y ^ e) = O.valuation (algebraMap K E a) := by
  classical
  set v := O.valuation
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  set P := minpoly K y
  have hMon : P.Monic := minpoly.monic hint
  set n := P.natDegree
  set t : ℕ → E := fun i => algebraMap K E (P.coeff i) * y ^ i with ht
  have hsum : ∑ i ∈ Finset.range (n + 1), t i = 0 := by
    have h0 := minpoly.aeval K y
    rw [Polynomial.aeval_eq_sum_range] at h0
    simpa [ht, Algebra.smul_def] using h0
  obtain ⟨i, hi, hMax4⟩ := Finset.exists_max_image (Finset.range (n + 1)) (fun j => v (t j))
    ⟨n, Finset.self_mem_range_succ n⟩
  have htBound6 : v (t n) ≠ 0 := by
    have hc : P.coeff n = 1 := hMon.coeff_natDegree
    simp [ht, hc, hy]
  have hti : v (t i) ≠ 0 := by
    intro h0
    have := hMax4 n (Finset.self_mem_range_succ n)
    exact htBound6 (le_antisymm (h0 ▸ this) zero_le)
  have hj : ∃ j ∈ Finset.range (n + 1), j ≠ i ∧ v (t j) = v (t i) := by
    by_contra hNonzero
    push Not at hNonzero
    have hlt : ∀ j ∈ (Finset.range (n + 1)).erase i, v (t j) < v (t i) := by
      intro j hj
      obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
      exact lt_of_le_of_ne (hMax4 j hjs) (hNonzero j hjs hji)
    have hRest := v.map_sum_lt hti hlt
    have imported_bound_spec : v (t i + ∑ j ∈ (Finset.range (n + 1)).erase i, t j) = v (t i) :=
      v.map_add_eq_of_lt_left hRest
    rw [Finset.add_sum_erase _ _ hi, hsum, map_zero] at imported_bound_spec
    exact hti imported_bound_spec.symm
  obtain ⟨j, -, hji, hvAux4⟩ := hj
  have hcoeff : ∀ m, v (t m) ≠ 0 → P.coeff m ≠ 0 := by
    intro m hm hc
    apply hm
    simp [ht, hc]
  have hvy : ∀ m : ℕ, v (y ^ m) ≠ 0 := fun m => by simp [hy]
  have key : ∀ p q : ℕ, p < q → v (t p) = v (t q) → v (t p) ≠ 0 →
      ∃ (e : ℕ) (a b : K), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
        v (algebraMap K E b * y ^ e) = v (algebraMap K E a) := by
    intro p q hpq hVal2 hp
    refine ⟨q - p, P.coeff p, P.coeff q, Nat.sub_pos_of_lt hpq, hcoeff p hp,
      hcoeff q (hVal2 ▸ hp), ?_⟩
    apply mul_right_cancel₀ (hvy p)
    rw [← map_mul, ← map_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hpq.le]
    exact hVal2.symm
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i h hvAux4 (hvAux4 ▸ hti)
  · exact key i j h hvAux4.symm hti

end ArithmeticCore.ImportedLogarithmicSpecialAck.DecompositionLogDescent
