/- Reading edition
Establishes monotonicity and elementary flagged box bounds, then derives bounds at larger
cardinalities and a global bound with explicit budget increases.
-/

module

public import P.Auxiliary.B.BalancedPairColoringBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FlaggedBoxInduction
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section

lemma dim_pos2 (w : ℕ) : 0 < size2 w := pow_pos (Nat.succ_pos _) 3

lemma dim_mono {w w' : ℕ} (e : w ≤ w') : size2 w ≤ size2 w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma dim_double_le (w : ℕ) : size2 (2 * w) ≤ 8 * size2 w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc size2 (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * size2 w := by rw [mul_pow, size2]; norm_num

lemma pow_two_clog_le_double {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {Frame2 : Frame} {T h i : ℕ} {p q : BoxBudget} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma flagged_box_budget_mono (H : FlaggedBoxBound Frame2 T h i p W N τ u) (e : p.Le q) (hF : Frame2.Flat i (i +
    q.f670928) h) : FlaggedBoxBound Frame2 T h i q W N τ u :=
  fun Q J CodeBit Kv _ _ _ _ a b c d => (H Q J CodeBit Kv a b c d).mono e hF

lemma global_flagged_box_budget_mono (H : GlobalFlaggedBoxBound Frame2 T h i p N τ u) (e : p.Le q) (hF :
    Frame2.Flat i (i + q.f670928) h) : GlobalFlaggedBoxBound Frame2 T h i q N τ u :=
  fun J CodeBit Kv _ _ _ b c d => (H J CodeBit Kv b c d).mono e hF

lemma flagged_box_params_antitone (H : FlaggedBoxBound Frame2 T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    FlaggedBoxBound Frame2 T h i p W' N' τ' u' :=
  fun Q J CodeBit Kv _ _ _ _ a' b' c' d' => H Q J CodeBit Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma flagged_box_direct_bound (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    FlaggedBoxBound Frame2 T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ hτ hu
  refine Box.of_dist_le2 ?_ fun x => IsSign.abelianProd fun g => IsSign.abelianProd fun q => IsSign.indicator2 _
  let := Val.empty2
  have one : hasSizeBound (1002 * (N * b * (k + 1) ^ 2)) (pairConsistencyIndicator (J := J) (CodeBit :=
      CodeBit) (Kv := Kv)) := flagged_consistency_cost_bound hIndexJ hN (by omega)
  exact hasFamilySizeWithAdvice.compare_of_coordinate_dependence (of_size_le (prod_uniform fun q : Q =>
      reindex_vars one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma flagged_box_double_exponent (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : FlaggedBoxBound Frame2 T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    FlaggedBoxBound Frame2 T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J CodeBit Kv _ _ _ _ hQ hIndexJ hτ hWitness
  have h5 : (card CodeBit + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card CodeBit + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have hCardQMulBound : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((paired_representation_small_index T η Q J CodeBit Kv (hIndexJ.trans hN)).mono ?_ le_rfl ?_)
      (H _ _ _ _ ?_ ?_ ?_ hWitness)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card CodeBit + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ hCardQMulBound
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card CodeBit + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ hCardQMulBound
  · simpa [BinaryVector] using hQ
  · simp [BinaryVector]
  · simp

lemma global_flagged_box_of_three_boxes (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu :
    (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : FlaggedBoxBound Frame2 T h i p 3 (16 * N') T u) :
    GlobalFlaggedBoxBound Frame2 T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J CodeBit Kv _ _ _ hIndexJ hτ hWitness
  have hPowLeU : ∀ e ≤ 12, (card CodeBit + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have hScaledCardBound : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((paired_representation_large_dimension T N' J CodeBit Kv hT (hIndexJ.trans hN) h1 ?_).mono
      (hScaledCardBound _ (hPowLeU 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) hWitness)
  · exact (Nat.mul_le_mul_left _ (hPowLeU 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact hScaledCardBound _ (by simpa using hPowLeU 1 (by norm_num))

end
end AuxiliaryTheory.SignedSumProduct.FlaggedBoxInduction
