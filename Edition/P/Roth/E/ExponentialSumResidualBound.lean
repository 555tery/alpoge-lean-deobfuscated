/- Reading edition
Bounds the absolute value of β minus a sum of coefficients times prime powers using bounds
on coefficients, bases and exponents. Uses this to derive a solution bound under a
reduction hypothesis.
-/

module
public import P.Roth.E.ExponentialZeroSetsAndPrimePowerSystems

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem abs_sub_sum_pow_le {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have hPointwise : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have hq5 : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) hq5 _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact hPointwise i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem exponential_sum_solution_bound (A : ℕ → ℕ) : SolutionBoundOfExponentBound A := by
  intro hReduced hSubobject s L D H q C C' b hq hCoeffAbs hC hC' hb n z hSolution
  obtain ⟨n', z₁, hMatched3, hn'⟩ := hReduced s L D H q C C' b hq hCoeffAbs hC hC' hb n z hSolution
  obtain ⟨-, -, -, -, -, -, hbound⟩ := hSubobject L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := hMatched3 r
    simp only [w]
    linarith
  have hwW : ∀ r, |w r| ≤ (linearResidualBound A s L H : ℤ) := fun r => by
    have := abs_sub_sum_pow_le H (eliminationHeightBound A s L H) q (C r) (b r) n' hCoeffAbs (hC r) (hb r) hn'
    simp only [w, linearResidualBound]
    push_cast
    exact this
  obtain ⟨z', hz', hzBound8⟩ := hbound w (linearResidualBound A s L H) hwW ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (hzBound8 d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold mixedSystemSolutionBound
    omega
  · have hle : minorDeterminantBound L H + L * minorDeterminantBound L H * (linearResidualBound A s L H + D * (H + 1) *
        minorDeterminantBound L H) ≤ mixedSystemSolutionBound A s L D H := by
      unfold mixedSystemSolutionBound
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end ArithmeticCore.Roth2.Subspace2
