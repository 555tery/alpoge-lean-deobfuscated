/- Reading edition
Defines the cost of moving a box bound back three levels while enlarging its value width
and proves suitable reduction constants exist for every exponent.
-/

module

public import P.Auxiliary.T.TwoStageAuxiliaryTransfer
public import P.Auxiliary.S.SparsePairConsistencyReduction
public import P.Auxiliary.L.LocalCircuitsWithAdvice
import P.Auxiliary.F.ForwardScaleAndCostEstimates
import P.Auxiliary.S.SparsePairConsistencyBoxTransfer

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def threeStepCost (x C K v w : ℕ) : BoxBudget := ⟨3, C * K * v * size2 w, C * K * v * size2 w, 0, x * v⟩

def HasThreeStepBoxReduction (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (Frame2 : Frame) (T h i₀ i₁ v₀ K n : ℕ),
    FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : BoxBudget), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    FlaggedBoxBound Frame2 T h (i + 3) p W' (c₂ * N) (τ + C) w → FlaggedBoxBound Frame2 T h i (threeStepCost x C K (W *
        N * w) w + p) W N τ (x * w)

private lemma add_rotate_last_two (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem exists_expansion_constants (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧
    x ≤ C ∧ HasThreeStepBoxReduction x c c₂ C := by
  obtain ⟨l, hSparse, hTransfer⟩ := ForwardStep.exists_sparse_pair_box_transfer
  obtain ⟨x, j, hj, hx⟩ := ForwardStep.exists_scale_and_exponent e l
  obtain ⟨C₁, tr⟩ := @transfer Val.empty2 (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @two_stage_transfer_of_next_level Val.empty2 x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, hCBound⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V Frame2 T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, hTransfer2, e1, e2, hSplit, hStepAux⟩ i W W' N k τ w p
    i0 one_le_I_two hN hk hw hWeightBound13 hNormFortyEight hW hWBound2 hNLower3 hWitness hc pb Q J CodeBit
        Kv _ _ _ _ hQ hIndexJ hStepBound9 hLogBound6
  have hELeC : E ≤ C := by omega
  have hESpec : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ hELeC).trans hw
  have hTauLe : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at hESpec; omega
  have hKSixLe : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have hNPos : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at hNLower3; omega
  have hCLeW : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have hWLePow : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ hNPos).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hWBound2)
  have hHalfLe : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hWLePow)
  have hCLeProd : C ≤ 2 ^ T * W * N :=
    hCLeW.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hNPos))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ hWitness).trans_eq (by ring)
  have ws : w ≤ K * w * size2 w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold size2; positivity))
  have hPhiApp := fun i' x' a b c => hφ V Frame2.D i' w x' (hTransfer2 i' a b) hStepAux hWeightBound13 hNormFortyEight c
  have HI := ins V Frame2.D i _ w _ (ForwardStep.local_factor_size_mono (local_factor_bound (hPhiApp i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V Frame2.D (i + 1) _ x' w _ a (local_factor_bound_of_le (hPhiApp (i + 1) x' (by omega) (by omega) a) a ws)
  have hStep := ForwardStep.admissible_scale_of_constant_bounds (K := K) (by omega) (show 1 ≤ w by omega) hCLeProd
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 hSplit
  have step := ForwardStep.pair_consistency_forward_step HI (hF.sub2 i0 (by omega) one_le_I_two) Q J CodeBit
      hQ hIndexJ hN hStepBound9 hk (by omega) (by omega) hESpec
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hELeC) hWBound2)
    (ForwardStep.admissible_scale_of_u_le hStep (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hELeC)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => hTransfer Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) hWLePow (by omega) hNLower3 hTauLe hKSixLe (by omega) hc pb
  obtain ⟨hScaledLe, hTagCapacity⟩ := ForwardStep.forward_step_size_bounds (U := C * K * (W * N * w) * size2 w) hCBound (by omega) ws
    (ForwardStep.succ_sq_le_twice_width_mul (by omega) hW (by omega) hNLower3) (by ring)
  refine ForwardStep.box_mono_of_depth_eq (ForwardStep.pair_box_of_value_card_le (by simpa using hLogBound6)
      step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add_rotate_last_two ..)) (Nat.add_le_add_right hScaledLe p.cm)
  · exact le_trans (le_of_eq (add_rotate_last_two ..)) (Nat.add_le_add_right hTagCapacity p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end AuxiliaryTheory.SignedSumProduct
