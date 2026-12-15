/- Reading edition
Shows that a small nonzero integer relation vanishing at x and avoiding state variables
yields an enlarged state, using the simple vanishing relation and the fact that dual
derivations act as partial derivatives.
-/

import P.Arithmetic.Q.QuantitativeDescentStatementsPart2

namespace ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
open MvPolynomial HeightFunctions

namespace RelationExtensionImpliesStateStep

theorem small_mono19 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : Small2 β m G) : Small2 β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem dual_sum_pderiv_eq_pderiv {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : NonsingularRelationSystem β x n} {v : τ → τ → F} (hWitness : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(hWitness s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(hWitness s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end RelationExtensionImpliesStateStep

open RelationExtensionImpliesStateStep in
theorem relation_extension_state_step : RelationExtensionImpliesStateStep := by
  intro hAdd hFiniteDegreeSteps τ F _ _ _ _ β x N E S v H hWitness hH hHs hVanish hx
  obtain ⟨H', s, hs, hSupportSubset, hDegSub, hx', hd, hbase⟩ := hFiniteDegreeSteps τ F β x E H hH hHs hx
  have hD3 : s ∉ S.D := hVanish s hs
  refine ⟨s, hD3, hAdd τ F β x N _ S v H' s hWitness (Nat.le_add_right _ _) (small_mono19 (Nat.le_add_left _ _) hDegSub) hx'
    hD3 ?_ hbase⟩
  rw [dual_sum_pderiv_eq_pderiv hWitness hD3 fun l hl => hVanish l (hSupportSubset hl)]
  exact hd

end ArithmeticCore.WeightedCopyFamily.QuantitativeMatrixDescent
