/- Reading edition
Proves that at a maximal state, the dual derivations annihilate all relation gradients and
no small nonzero integer relation avoids the state variables, using monotonicity of the
iterated degree bounds.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open MvPolynomial

namespace StepImpliesMaximalConsequences

theorem local_constant_log_sum_succ (e : ℕ → ℕ) (U j : ℕ) : iteratedTagCoordMap e U (j + 1) = tagCoordMap e (iteratedTagCoordMap e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem local_constant_log_sum_le_succ (e : ℕ → ℕ) (U j : ℕ) : iteratedTagCoordMap e U j ≤ iteratedTagCoordMap e U (j + 1) := by
  rw [local_constant_log_sum_succ]
  exact Nat.le_add_right _ _

theorem le_local_constant_log_sum (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ iteratedTagCoordMap e U j
  | 0 => le_rfl
  | j + 1 => (le_local_constant_log_sum e U j).trans (local_constant_log_sum_le_succ e U j)

theorem small_mono20 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : HeightFunctions.Small2 β n G) : HeightFunctions.Small2 β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end StepImpliesMaximalConsequences

open StepImpliesMaximalConsequences in
theorem maximal_state_consequences : StepImpliesMaximalConsequences := by
  intro hAdd hFiber τ F _ _ _ _ β x e U j S v ι ρ hWitness hcard hmax hUpper hZeroTerm
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra hNonzero
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s hWitness (local_constant_log_sum_le_succ e U j)
      (small_mono20 (le_local_constant_log_sum e U (j + 1)) (hUpper i)) (hZeroTerm i) hs hNonzero (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, hVecAux, hHx⟩
    obtain ⟨s, hs, S', hS'⟩ := hFiber τ F β x _ _ S v H hWitness hH hHs hVecAux hHx
    rw [local_constant_log_sum_succ] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
