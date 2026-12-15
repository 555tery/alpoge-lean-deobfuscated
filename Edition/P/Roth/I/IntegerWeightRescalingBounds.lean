/- Reading edition
Establishes upper and lower bounds for rescaling a finite tuple of natural numbers by a
positive scale factor so that each rescaled entry stays below r² while controlling the
total sum.
-/

module
public import P.Roth.N.NormalHeightAndExponentRescaling

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

theorem one_le_exponent_divisor {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) : 1 ≤ exponentDivisor r a := by
  unfold exponentDivisor
  split_ifs with h
  · exact le_rfl
  · rw [not_le] at h
    exact Nat.div_pos (by nlinarith) (by omega)

theorem exponent_divisor_sub_one_mul_le_sup {N : ℕ} (r : ℕ) (a : Fin N → ℕ) :
    (exponentDivisor r a - 1) * r ≤ Finset.univ.sup a := by
  unfold exponentDivisor
  split_ifs with h
  · simp
  · calc (Finset.univ.sup a / r - 1) * r ≤ Finset.univ.sup a / r * r :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ Finset.univ.sup a := Nat.div_mul_le_self _ _

theorem sup_le_sum_nat {N : ℕ} (a : Fin N → ℕ) : Finset.univ.sup a ≤ ∑ i, a i :=
  Finset.sup_le fun i _ => Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

theorem reduced_exponent_le_sq {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    reducedExponent r a i ≤ r ^ 2 := by
  have hai : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  unfold reducedExponent exponentDivisor
  split_ifs with h
  · simpa using hai.trans h
  · rw [not_le] at h
    set M := Finset.univ.sup a
    have hr0 : 0 < r := by omega
    have hk : 1 ≤ M / r := Nat.div_pos (by nlinarith) hr0
    have hlt : M < M / r * r + r := Nat.lt_div_mul_add hr0
    have hM : M ≤ M / r * r ^ 2 := by nlinarith
    calc a i / (M / r) ≤ M / (M / r) := Nat.div_le_div_right hai
      _ ≤ r ^ 2 := Nat.div_le_of_le_mul (by linarith)

theorem succ_le_divisor_mul_reduced_add_divisor {N : ℕ} {r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) (i : Fin N) :
    a i + 1 ≤ exponentDivisor r a * reducedExponent r a i + exponentDivisor r a := by
  have hk := one_le_exponent_divisor hr a
  have h1 := Nat.div_add_mod (a i) (exponentDivisor r a)
  have h2 := Nat.mod_lt (a i) (show 0 < exponentDivisor r a by omega)
  unfold reducedExponent
  omega

theorem exponent_rescaling_bounds : ExponentRescalingBounds := by
  intro N r a hr
  have hk := one_le_exponent_divisor hr a
  have hsum : (∑ i, a i) + N ≤ exponentDivisor r a * (∑ i, reducedExponent r a i) + N * exponentDivisor r a := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => succ_le_divisor_mul_reduced_add_divisor hr a i
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using this
  have hSumLower : (exponentDivisor r a - 1) * r ≤ ∑ i, a i :=
    (exponent_divisor_sub_one_mul_le_sup r a).trans (sup_le_sum_nat a)
  refine ⟨reduced_exponent_le_sq hr a, ?_, hk, fun h1 => ?_⟩
  · set A := ∑ i, a i
    set E := ∑ i, reducedExponent r a i
    set k := exponentDivisor r a
    have hKSubMulLe : ((k : ℝ) - 1) * r ≤ A := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [Nat.cast_sub hk]; ring
      rw [← this]; exact_mod_cast hSumLower
    have hsum' : (A : ℝ) + N ≤ k * E + N * k := by exact_mod_cast hsum
    have hRPos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hKSubLeDiv : (k : ℝ) - 1 ≤ A / r := by rw [le_div_iff₀ hRPos]; exact hKSubMulLe
    have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hKSubLeDiv hN
    rw [mul_div_assoc]
    nlinarith
  · unfold exponentDivisor
    split_ifs with h
    · exact h1
    · exact (Nat.div_le_self _ _).trans (sup_le_sum_nat a)

end ArithmeticCore.Roth2.Subspace2
