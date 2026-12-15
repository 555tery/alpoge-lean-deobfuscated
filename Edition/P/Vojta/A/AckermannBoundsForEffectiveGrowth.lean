/- Reading edition
Bounds towers and repeated growth amplification by Ackermann functions, obtains the
imported Vojta bound ack 12 (g + 5), and assembles a conditional effective statement.
-/

import P.Vojta.T.TopLevelAssemblyOfImportedInputs
import P.Arithmetic.E.ExplicitTowerBoundsForAbcConstants

namespace ArithmeticCore.V.Vojta
open ArithmeticCore.E ArithmeticCore.E.TowerArith StatementData

theorem iterate_ack_le_ack_succ (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem eight_mul_two_pow_le_ack_add_three {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem amplify_growth_le_ack_succ_iterate {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    jump2 G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_le_ack_succ m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := eight_mul_two_pow_le_ack_add_three (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_amplify_le_ack_iterate {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : jump2^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact amplify_growth_le_ack_succ_iterate (by omega) ih b

theorem tower_le_ack_four (h y : ℕ) : expTower h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (iterate_ack_le_ack_succ 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', expTower]
    have h₁ := eight_mul_two_pow_le_ack_add_three le_rfl (expTower h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (expTower h y)
    omega

theorem imported_base_tower_bound (k : ℕ) : ImportedBelow 6 (k + 20) 170 (importedBaseBound importedConstantZero importedBlockSize k) := by
  have hy : 20 ≤ k + 20 := by omega
  have small : ∀ {h j : ℕ}, j ≤ k + 2 → ImportedBelow h (k + 20) 0 j := fun hj =>
    tower_bound_of_le_two_pow (le_trans (by omega) (Nat.lt_two_pow_self (n := k + 20 + 0)).le)
  have term : ∀ j ∈ Finset.range (k + 1), (importedConstantZero (importedBlockSize j) + 1) * (importedBlockSize j + 1) ≤ 2 ^ 2 ^ expTower 6 (k + 20 + 164) := by
    intro j hj
    have hs : ImportedBelow 0 (k + 20) 30 (importedBlockSize j) := block_size_tower_bound hy (small (by have := Finset.mem_range.1 hj; omega))
    have hB := (integer_vanishing_tower_bound (le_add_right hy) hs.absorb_shift).restore_shift
    exact ((hB.add (small (by omega))).mul (hs.up.up.up.up.up.up.add (small (by omega)))).mono (by decide)
  have hsum := Finset.sum_le_card_nsmul _ _ _ term
  rw [Finset.card_range, smul_eq_mul] at hsum
  have hProdBound : ImportedBelow 6 (k + 20) _ _ := ((small (by omega : k + 1 ≤ k + 2)).mul
    (show ImportedBelow 6 (k + 20) 164 (2 ^ 2 ^ expTower 6 (k + 20 + 164)) from le_rfl)).of_le2 hsum
  exact ((((small le_rfl).compare_rescaled_matrices (small (h := 5) le_rfl))).add hProdBound).mono (by decide)

theorem imported_base_le_ack_four_iterate (k : ℕ) : importedBaseBound importedConstantZero importedBlockSize k ≤ (ack 4)^[5] k := by
  refine le_trans (imported_base_tower_bound k) (le_trans (tower_le_ack_four 8 (k + 20 + 170)) ?_)
  rw [Function.iterate_succ_apply']
  refine ack_mono_right 4 ?_
  have h₁ : k + 5 ≤ ack 4 k := by have := add_add_one_le_ack 4 k; omega
  have h₂ := eight_mul_two_pow_le_ack_add_three (m := 4) (by omega) (k + 5)
  have h₃ : k < 2 ^ k := Nat.lt_two_pow_self
  have h₄ := ack_mono_right 4 h₁
  have h₅ := lt_ack_right 4 (ack 4 (ack 4 k))
  have h₆ := lt_ack_right 4 (ack 4 (ack 4 (ack 4 k)))
  rw [pow_add] at h₂
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  omega

theorem imported_vojta_le_ack_twelve (g : ℕ) : importedVojtaBound importedConstantZero importedBlockSize g ≤ ack 12 (g + 5) := by
  rw [Nat.add_comm]
  exact (iterate_amplify_le_ack_iterate imported_base_le_ack_four_iterate 7 g).trans (iterate_ack_le_ack_succ 11 5 g)

theorem effective_statement_above_vojta_bound (base : PrimeSelectionGrowthOfVanishing) (next : StateReductionOfLift) (size : SizeBoundsOfThreeJumps) (gate : ModelRelationOfPrimeSelection) (step : DescentAlternativesOfModelRelation)
    (sectionFamily_exists : TangentExceptionOfStateDescent) (effective_height_results : HeightBoundsOfTangentException) {B importedBlockSize : ℕ → ℕ} (hBase47 : uniformIntegerVanishing B) (pass : numberFieldVanishingReduction importedBlockSize) :
    HoldsAbove (importedVojtaBound B importedBlockSize) EffectiveHeightBounds2 := by
  obtain ⟨h₀, hc⟩ := base B importedBlockSize hBase47 pass
  unfold importedVojtaBound
  generalize importedBaseBound B importedBlockSize = G at h₀ hc
  have mid : ∀ i j, IteratedLift j (jump2^[i] G) (jump2^[j + i] G) := fun i j =>
    ⟨h₀.jump_iterate_step_bounded i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : RegularStateDescentAlternatives (jump2^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : RegularStateReduction (jump2^[4] G) := next _ _ (IteratedLift.lift (i := 0) ⟨h₀, h₀.jump_iterate_mono 1 3⟩)
  exact fun _ hG => effective_height_results _ _ ⟨h₀.jump_iterate_step_bounded 6, fun b => ((mid 6 1).2 b).trans (hG b)⟩
    (fun _ h => size _ _ ⟨h₀, fun b => (h₀.jump_iterate_mono 3 3 b).trans (h b)⟩)
    fun _ h => sectionFamily_exists _ _ ⟨h₀.jump_iterate_step_bounded 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end ArithmeticCore.V.Vojta
