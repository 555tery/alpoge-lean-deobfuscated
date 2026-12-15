/- Reading edition
Chooses intermediate widths and exponents to transfer flagged box bounds across three
frame levels and iterates the transfer with explicit cumulative budgets.
-/

module

public import P.Auxiliary.T.ThreeStepBoxReduction
public import P.Auxiliary.F.FlaggedBoxBudgetAndScaleBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FlaggedBoxInduction
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
noncomputable section

lemma exists_box_step_parameters {x c c₂ C η k W G w v : ℕ} (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂) (hC : c₂ ≤ 2 ^ C)
    (hG : c₂ ≤ G) (hw : 0 < w) (hη : 2 * η ≤ k + 1) (hW : W * 2 ^ k * (x * w) ≤ v) (hWitness : G * 2 ^ η * (x * w) ≤ v) :
    ∃ W₁ W' k', W * (2 * 2 ^ η) ≤ W₁ ∧ G ≤ W₁ ∧ x * (W₁ * (3 * 2 ^ η) * w) ≤ 12 * v ∧
      v ≤ x * (W₁ * (3 * 2 ^ η) * w) ∧ c * W₁ ≤ c₂ * W' ∧ c₂ * (3 * 2 ^ η) ≤ 2 ^ k' ∧ k' ≤ η + 2 + C ∧
      W' * 2 ^ k' * w ≤ v := by
  have x0 : 0 < x := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = 2 ^ η * (x * w) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  obtain ⟨W₁, hW₁⟩ : ∃ W₁, W₁ = 4 * v / d := ⟨_, rfl⟩
  have up : W₁ * d ≤ 4 * v := hW₁ ▸ Nat.div_mul_le_self _ _
  have lo : 4 * v < W₁ * d + d := hW₁ ▸ Nat.lt_div_mul_add d0
  have hScaledProductEq : x * (W₁ * (3 * 2 ^ η) * w) = 3 * (W₁ * d) := by rw [hd]; ring
  have hGDMulLeV : G * d ≤ v := by rwa [hd, ← mul_assoc]
  have h2 : G ≤ W₁ := hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 (by omega)
  have hDLeWMulD : d ≤ W₁ * d := Nat.le_mul_of_pos_left _ (by omega)
  have cl := pow_two_clog_le_double h0
  refine ⟨W₁, c * W₁ / c₂ + 1, η + 2 + Nat.clog 2 c₂, ?_, h2, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · refine hW₁ ▸ (Nat.le_div_iff_mul_le d0).2 ?_
    calc W * (2 * 2 ^ η) * d = 2 * (W * 2 ^ (2 * η) * (x * w)) := by rw [hd]; ring
      _ ≤ 2 * (W * 2 ^ (k + 1) * (x * w)) := by gcongr
      _ = 4 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 4 * v := by omega
  · exact (Nat.lt_mul_div_succ _ h0).le
  · calc c₂ * (3 * 2 ^ η) ≤ 2 ^ Nat.clog 2 c₂ * (4 * 2 ^ η) :=
          Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (by omega)
      _ = _ := by ring
  · have := (Nat.clog_le_iff_le_pow one_lt_two).2 hC
    omega
  · have e1 : (c * W₁ / c₂ + 1) * c₂ ≤ 2 * (c * W₁) := by
      have := Nat.div_mul_le_self (c * W₁) c₂
      have : W₁ ≤ c * W₁ := Nat.le_mul_of_pos_left _ hc
      rw [add_mul]; omega
    refine Nat.le_of_mul_le_mul_left ?_ x0
    calc x * ((c * W₁ / c₂ + 1) * 2 ^ (η + 2 + Nat.clog 2 c₂) * w)
        = 4 * ((c * W₁ / c₂ + 1) * 2 ^ Nat.clog 2 c₂) * d := by rw [hd]; ring
      _ ≤ 4 * ((c * W₁ / c₂ + 1) * (2 * c₂)) * d := by gcongr
      _ = 8 * ((c * W₁ / c₂ + 1) * c₂) * d := by ring
      _ ≤ 8 * (2 * (c * W₁)) * d := by gcongr
      _ = 16 * c * (W₁ * d) := by ring
      _ ≤ 16 * c * (4 * v) := by gcongr
      _ = 64 * c * v := by ring
      _ ≤ x * v := by gcongr

variable {x c c₂ C : ℕ} {V : Val} {Frame2 : Frame} {T h i₀ i₁ v₀ K n v M : ℕ}

lemma importedProjectiveLevelBound (H : HasThreeStepBoxReduction x c c₂ C) (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n)
    (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {i W N k η τ w : ℕ} {p : BoxBudget} (hi : i₀ ≤ i)
    (hi' : i + (3 + p.f670928) ≤ i₁) (hN : N ≤ 2 ^ k) (hk : k ≤ 2 * η) (hη : 2 * η ≤ k + 1) (hτ : (τ + η + 1) ^ 5 ≤ w)
    (hτ' : C * (2 * (η + 2) + 1) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w) (hW : W * 2 ^ k * (x * w) ≤ v)
    (hWitness : 2 ^ (T / 2 + C) * 2 ^ η * (x * w) ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * size2 w) ≤ M)
    (next : ∀ W' k', k' ≤ η + 2 + C → W' * 2 ^ k' * w ≤ v → FlaggedBoxBound Frame2 T h (i + 3) p W' (2 ^ k') (2 * (η + 2) + C) w) :
    FlaggedBoxBound Frame2 T h i (⟨3, M, M, 0, 12 * v⟩ + p) W N τ (x * w) := by
  obtain ⟨hF, -, hBoxHyp, -, hStepHyp, K0, -⟩ := id E
  obtain ⟨W₁, W', k', a1, a2, a3, hWidthBound2, hStepBound, hScaleBound, a7, hBoxStepConclusion⟩ :=
      exists_box_step_parameters (G := 2 ^ (T / 2 + C)) hx hc h0 hC
    (hC.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega) hη hW hWitness
  have x0 : 0 < x := by omega
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = W₁ * (3 * 2 ^ η) * w := ⟨_, rfl⟩
  have hFirstVLeV : v₁ ≤ v := by
    have : 12 * v₁ ≤ x * v₁ := Nat.mul_le_mul_right _ (by omega)
    rw [← hv₁] at a3; omega
  have hScaledWidthLeFirstV : W₁ * (3 * 2 ^ η) ≤ v₁ := hv₁ ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hWLeScaledW : w ≤ 3 * 2 ^ η * w := Nat.le_mul_of_pos_left _ (by positivity)
  have step := H V Frame2 T h i₀ i₁ v₀ K n E i W₁ W' (3 * 2 ^ η) (η + 2) (2 * (η + 2)) w p hi (by omega)
    (by rw [pow_add]; omega) le_rfl hτ' hn (by omega) a2 ((Nat.mul_le_mul_left _ (hScaledWidthLeFirstV.trans
        hFirstVLeV)).trans hT) (by omega)
    (Nat.le_of_mul_le_mul_left (hv₀.trans hWidthBound2) x0) hStepBound (flagged_box_params_antitone
        (next W' k' a7 hBoxStepConclusion) le_rfl hScaleBound le_rfl le_rfl)
  have pad : W * 2 ^ (2 * η) * (x * w) ≤ 2 * v :=
    calc W * 2 ^ (2 * η) * (x * w) ≤ W * 2 ^ (k + 1) * (x * w) := by gcongr
      _ = 2 * (W * 2 ^ k * (x * w)) := by ring
      _ ≤ 2 * v := by omega
  have hScaleBound10 := flagged_box_double_exponent (τ := τ) (hN.trans (Nat.pow_le_pow_right two_pos hk))
      (hτ.trans (Nat.le_mul_of_pos_left _ x0))
    pad (flagged_box_params_antitone step a1 le_rfl (by omega) le_rfl)
  refine flagged_box_budget_mono hScaleBound10 ?_ (hF.sub2 hi (by omega) hi')
  have c1 : v ≤ K * v * size2 w := (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (dim_pos2 w))
  have c2 : C * K * v₁ * size2 w ≤ C * (K * v * size2 w) := by
    calc C * K * v₁ * size2 w ≤ C * K * v * size2 w := by gcongr
      _ = _ := by ring
  rw [add_mul] at hM
  rw [← hv₁] at a3 ⊢
  refine ⟨le_rfl, ?_, ?_, le_rfl, ?_⟩
  · show C * K * v₁ * size2 w + p.cm + 40 * (2 * v) ≤ M + p.cm
    omega
  · show C * K * v₁ * size2 w + p.s + (2 * 10 ^ 15 * (2 * v) + 40 * (2 * v)) ≤ M + p.s
    omega
  · show x * v₁ + p.S + 0 ≤ 12 * v + p.S
    omega

lemma basic_companion (H : HasThreeStepBoxReduction x c c₂ C) (E : FrameSetup V Frame2 x C T h i₀ i₁ v₀ K n)
    (hx : 64 * c ≤ x) (hc : 0 < c) (h0 : 0 < c₂)
    (hC : c₂ ≤ 2 ^ C) (hv₀ : x * v₀ ≤ v) (hT : C * v ≤ 2 ^ T) {B R w u : ℕ} (hB : 2 * C + 5 ≤ B) (hR : 2 * B ≤ R)
    (hWidthPow : (R + 2 * B + 4) ^ 5 ≤ w) (hWidthMul : C * (B + 6) ≤ w) (hn : n ∣ w) (hw : 48 * T ≤ w)
    (hWitness : 2 ^ (T / 2 + C) * 2 ^ B * u ≤ v) (hM : (C + 5 * 10 ^ 15) * (K * v * size2 u) ≤ M)
    (hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ M) (l : ℕ) :
    ∀ i W N k τ, i₀ ≤ i → i + 3 * l ≤ i₁ → N ≤ 2 ^ k → k ≤ 2 ^ l + 2 * C + 5 → k ≤ B → τ ≤ R → x ^ l * w ≤ u →
      W * 2 ^ k * (x ^ l * w) ≤ v → FlaggedBoxBound Frame2 T h i ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩ W N τ (x ^ l * w) := by
  have hF := E.1
  induction l with
  | zero =>
    intro i W N k τ hi hi' hN hk hTau7 hτ _ hW
    rw [pow_zero, one_mul] at hW ⊢
    have hw' : R + 2 * B + 4 ≤ w := (Nat.le_self_pow (by norm_num) _).trans hWidthPow
    refine flagged_box_budget_mono (flagged_box_direct_bound (b := 2 * w) hN (by omega)) ⟨le_rfl, Nat.zero_le _,
        ?_, le_rfl, Nat.zero_le _⟩
      (hF.sub2 hi (by omega) hi')
    calc W * (1002 * (N * (2 * w) * (k + 1) ^ 2)) ≤ W * (1002 * (2 ^ k * (2 * w) * (2 * C + 7) ^ 2)) := by
          gcongr W * (1002 * (?_ * (2 * w) * ?_ ^ 2)); omega
      _ = 2004 * (2 * C + 7) ^ 2 * (W * 2 ^ k * w) := by ring
      _ ≤ 2004 * (2 * C + 7) ^ 2 * v := Nat.mul_le_mul_left _ hW
      _ ≤ (0 + 1) * M := by omega
  | succ l ih =>
    intro i W N k τ hi hi' hN hk hTau7 hτ hu hW
    have x0 : 0 < x := by omega
    have e : x ^ (l + 1) * w = x * (x ^ l * w) := by ring
    rw [e] at hu hW ⊢
    rw [pow_succ] at hk
    have hWLePowMulW : w ≤ x ^ l * w := Nat.le_mul_of_pos_left _ (pow_pos x0 l)
    have hPowMulWLeU : x ^ l * w ≤ u := (Nat.le_mul_of_pos_left _ x0).trans hu
    have L := importedProjectiveLevelBound (η := (k + 1) / 2) (τ := τ) (M := M)
      (p := ⟨3 * l, (l + 1) * M, (l + 1) * M, 0, 12 * l * v⟩) H E hx hc h0 hC hv₀ hT hi
      (show i + (3 + 3 * l) ≤ i₁ by omega)
      hN (by omega) (by omega) (((Nat.pow_le_pow_left (by omega) 5).trans hWidthPow).trans hWLePowMulW)
      (((Nat.mul_le_mul_left _ (by omega)).trans hWidthMul).trans hWLePowMulW) (hn.mul_left _) (hw.trans hWLePowMulW) hW
      (le_trans (by gcongr; omega) hWitness) (le_trans (by gcongr; exact dim_mono hPowMulWLeU) hM)
      fun W' k' a b => ih (i + 3) W' _ k' _ (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) hPowMulWLeU b
    refine flagged_box_budget_mono L ⟨?_, ?_, ?_, le_rfl, ?_⟩ (hF.sub2 hi (by omega) hi')
    · show 3 + 3 * l ≤ 3 * (l + 1)
      omega
    · exact (show M + (l + 1) * M = (l + 1 + 1) * M by ring).le
    · exact (show M + (l + 1) * M = (l + 1 + 1) * M by ring).le
    · exact (show 12 * v + 12 * l * v = 12 * (l + 1) * v by ring).le

end
end AuxiliaryTheory.SignedSumProduct.FlaggedBoxInduction
