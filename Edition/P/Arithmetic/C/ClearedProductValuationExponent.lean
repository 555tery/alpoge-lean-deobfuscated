/- Reading edition
Combines valuation bounds for q, the scaled generators and qx to bound q^(e+1)fx with
exponent c(e+1) when f has exponent e.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements

@[expose] public section
namespace ArithmeticCore.Complete2.BoundedFunctionsDimReduction

theorem valuation_bound_cleared_product {k K ι : Type} [Field k] [Field K] [Algebra k K] [Finite ι] {n : ℕ}
    {τ : Fin n → K} {b : ι → K} {c e : ℕ} {q f x : K} (hq : IsValuativelyBounded k τ c q)
    (hqb : ∀ i, IsValuativelyBounded k τ c (q * b i)) (hQXBounded : IsValuativelyBounded k τ c (q * x))
    (hf : IsValuativelyBounded k b e f) : IsValuativelyBounded k τ (c * (e + 1)) (q ^ (e + 1) * f * x) := by
  intro O hk B hB hτ
  have hq' := hq O hk B hB hτ
  have hEvalAux9 := hQXBounded O hk B hB hτ
  obtain ⟨B', hOneLeProd5, hValLe13, hBoundAux11⟩ : ∃ B', 1 ≤ B' ∧ (∀ i, O.valuation (b i) ≤ B') ∧
      O.valuation q * B' ≤ B ^ c := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, le_rfl, fun i => isEmptyElim i, by rw [mul_one]; exact hq'⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (b i)
      refine ⟨max 1 (O.valuation (b i₀)), le_max_left _ _, fun i => (hi₀ i).trans (le_max_right _ _), ?_⟩
      rcases le_total 1 (O.valuation (b i₀)) with h | h
      · rw [max_eq_right h, ← map_mul]
        exact hqb i₀ O hk B hB hτ
      · rw [max_eq_left h, mul_one]
        exact hq'
  have hf' : O.valuation f ≤ B' ^ e := hf O hk B' hOneLeProd5 hValLe13
  calc O.valuation (q ^ (e + 1) * f * x)
      = O.valuation q ^ e * O.valuation f * O.valuation (q * x) := by
        rw [map_mul, map_mul, map_pow, map_mul, pow_succ]; ac_rfl
    _ ≤ O.valuation q ^ e * B' ^ e * B ^ c := by gcongr
    _ = (O.valuation q * B') ^ e * B ^ c := by rw [mul_pow]
    _ ≤ (B ^ c) ^ e * B ^ c := by gcongr
    _ = B ^ (c * (e + 1)) := by rw [← pow_mul, ← pow_add, Nat.mul_succ]

end ArithmeticCore.Complete2.BoundedFunctionsDimReduction
