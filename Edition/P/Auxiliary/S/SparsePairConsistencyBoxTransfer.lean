/- Reading edition
Transfers a box hypothesis at enlarged index bounds to a pair consistency box restricted
by a predicate accepting inputs of bounded weight.
-/

module

public import P.Auxiliary.S.SparsePairConsistencyReduction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

theorem exists_sparse_pair_box_transfer : ∃ l, 1 ≤ l ∧ ∀ [Val] {Frame2 : Frame} {T h i W W' N j k τ τ' w :
    ℕ} {p : BoxBudget} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    FlaggedBoxBound Frame2 T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ Good : (BinaryVector T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
      Box Frame2 h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : BinaryVector T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          indicator2 (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * flaggedConsistencyProduct y := by
  obtain ⟨l₀, hBaseSpec⟩ := exists_sparse_pair_reduction
  refine ⟨l₀ + 1, by omega, fun {_ Frame2 T h i W W' N j k τ τ' w p} Q J _ _ hQ hIndexJ hN hW hWPrime hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have hSuccPos : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, Good, a1, a2, a3, hConstructionBound⟩ := hBaseSpec T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (hIndexJ.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW hWPrime hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have hScaledBound : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨Good, a3, Box.use (hConstructionBound.mono (Nat.mul_le_mul hScaledBound (by simp; omega)) le_rfl
    (Nat.mul_le_mul hScaledBound (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
