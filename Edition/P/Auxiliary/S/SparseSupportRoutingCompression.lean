/- Reading edition
Constructs injective routing for masks satisfying a weight threshold, with explicit bounds
on the output alphabet and the shifted auxiliary representation.
-/

module

public import P.Auxiliary.I.InnerProductAndCollisionHashing
public import P.Auxiliary.L.LocalCircuitsWithAdvice
public import P.Auxiliary.I.InjectiveSupportRouting
import P.Auxiliary.T.TwoStageShiftedLoadBalancing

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
attribute [local instance] Val.empty2

private lemma next_dyadic_multiple_bounds {W i : ℕ} (h : 2 ^ i ≤ W) : W ≤ 2 ^ i * (W / 2 ^ i + 1) ∧ 2 ^ i * (W / 2 ^ i + 1) ≤ 2 * W := by
  have := Nat.mul_div_le W (2 ^ i)
  exact ⟨(Nat.lt_mul_div_succ _ (Nat.two_pow_pos i)).le, by rw [mul_add]; omega⟩

theorem exists_bounded_masked_pushforward : ∃ c, ∀ (T W j κ : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv], card Q ≤ W → κ ≤ j →
    2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    ∃ (Q' : Type) (_ : Fintype Q') (Good : (BinaryVector T × Q → F) → Prop) (ν : (BinaryVector T × Q → F) →
        BinaryVector T × Q → BinaryVector T × Q'),
      2 ^ κ * card Q' ≤ c * (j + 1) ^ 3 * W ∧ (∀ S, 2 ^ κ * wt S ≤ 2 * W * 2 ^ T → Good S) ∧
      (∀ S, Good S → Set.InjOn (ν S) {p | S p = 1}) ∧
      hasTranslationInvariantSize (c * (j + 1) ^ 4 * W * (card Kv + T + 1)) fun x : BinaryVector T → Q ⊕ (Q ⊕ Q') × Kv → F =>
        indicator2 (Good (fun p => x p.1 (.inl p.2)) ∧ ∀ g q k, x g (.inr (.inr q, k)) =
          maskedPushforward (fun p => x p.1 (.inl p.2)) (ν fun p => x p.1 (.inl p.2))
            (fun p => x p.1 (.inr (.inl p.2, k))) (g, q)) := by
  obtain ⟨c, c0, scaledGermValuation⟩ := SupportRouting.scaledGermValuation
  obtain ⟨c', con⟩ := localPairing
  obtain ⟨C, hC⟩ : ∃ C, C = 11 * c ^ 2 := ⟨_, rfl⟩
  refine ⟨2 * c + 2 * c * (C + 4) + 2 * c ^ 2 + 2 * c ^ 2 * (C + 4) + 2 * c' * C * (C + 4),
    fun T W j κ Q Kv _ _ hQ hκ hW hT => ?_⟩
  obtain ⟨T₁, T₂, ι₁, ι₂, hT₁, hT₂, hsum, cover⟩ := SupportRouting.exists_balanced_address_split T
  have hHalfAddJLe : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hT)
  have hPowLeW : ∀ i ≤ j, 2 ^ i ≤ W := fun i hi => (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  obtain ⟨ha, hRoundedJ⟩ := next_dyadic_multiple_bounds (hPowLeW j le_rfl)
  obtain ⟨ha', hRoundedKappa⟩ := next_dyadic_multiple_bounds (hPowLeW κ hκ)
  have hDivSuccLe : W / 2 ^ j + 1 ≤ W / 2 ^ κ + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (Nat.pow_le_pow_right two_pos hκ) (Nat.two_pow_pos κ))
  have hPowLeDivSucc : ∀ t ≤ T / 2 + 1, 2 ^ t ≤ W / 2 ^ j + 1 := fun t ht => Nat.le_succ_of_le
    ((Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 (le_trans (by rw [← pow_add]; gcongr) hW))
  generalize W / 2 ^ j + 1 = a, W / 2 ^ κ + 1 = a' at *
  obtain ⟨b, hb⟩ : ∃ b, b = c * (j + 1) := ⟨_, rfl⟩
  have hBPos : 0 < b := hb ▸ by positivity
  have hBSqEq : 11 * b ^ 2 = C * (j + 1) ^ 2 := by rw [hb, hC]; ring
  obtain ⟨k, hk⟩ : ∃ k, k = C + 2 * j + T + 1 := ⟨_, rfl⟩
  have hScaledBSqLePow : 11 * b ^ 2 * (2 * W) ≤ 2 ^ k := by
    calc 11 * b ^ 2 * (2 * W) ≤ 2 ^ C * (2 ^ j) ^ 2 * (2 * 2 ^ T) := by
          rw [hBSqEq]; gcongr
          exacts [Nat.lt_two_pow_self.le, Nat.lt_two_pow_self]
      _ = 2 ^ k := by rw [hk]; ring
  have hN₂ : 2 ^ j * (b * a) ≤ b * (2 * W) := by rw [mul_left_comm]; gcongr
  have hN₃ : 2 ^ κ * (11 * b ^ 2 * a') ≤ 11 * b ^ 2 * (2 * W) := by rw [mul_left_comm]; gcongr
  have hb2 : b ≤ 11 * b ^ 2 := by nlinarith
  obtain ⟨Q₁, _, G₁, ν₁, hQ₁, g₁, m₁, n₁⟩ := scaledGermValuation T Q (Option Kv) T₁ ι₁ j a k (hQ.trans ha)
    (hRoundedJ.trans (le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hScaledBSqLePow)) (hPowLeDivSucc _ hT₁)
  rw [← hb] at hQ₁ n₁
  obtain ⟨Q₂, _, G₂, ν₂, hQ₂, g₂, m₂, n₂⟩ := scaledGermValuation T Q₁ (Option Kv) T₂ ι₂ j (b * a) k (by rwa [mul_left_comm])
    (hN₂.trans (le_trans (Nat.mul_le_mul_right _ hb2) hScaledBSqLePow)) ((hPowLeDivSucc _ hT₂).trans (Nat.le_mul_of_pos_left _ hBPos))
  rw [← hb] at hQ₂ n₂
  replace hQ₁ : card Q₁ ≤ b * (2 * W) := hQ₁.trans (Nat.mul_le_mul_left _ hRoundedJ)
  replace hQ₂ : card Q₂ ≤ b * (b * (2 * W)) := hQ₂.trans (Nat.mul_le_mul_left _ hN₂)
  obtain ⟨Q', _, hQConstruction, hQ', m₃⟩ := con Q₂ Kv κ (11 * b ^ 2 * a') k
    (hQ₂.trans (by nlinarith [Nat.mul_le_mul_left (b ^ 2) ha', Nat.zero_le (b ^ 2 * (2 ^ κ * a'))]))
    (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos κ)) (hN₃.trans hScaledBSqLePow))
  have all := m₁.comp (m₂.comp (SupportRouting.HasBoundedRouting.shift (T := T) (Good := fun S => wt S ≤ 11 * b ^ 2 * a') m₃ 0))
  refine ⟨Q', inferInstance, _, _, ?slots, fun S hS => ⟨g₁ _, g₂ _, fun g => ?good⟩, all.mono ?size⟩
  case slots =>
    calc 2 ^ κ * card Q' ≤ 2 ^ κ * (c' * (j + 1) * (11 * b ^ 2 * a')) :=
          Nat.mul_le_mul_left _ (hQ'.trans (by gcongr))
      _ = c' * (j + 1) * (2 ^ κ * (11 * b ^ 2 * a')) := by ring
      _ ≤ c' * (j + 1) * (11 * b ^ 2 * (2 * W)) := by gcongr
      _ = 2 * c' * C * 1 * (j + 1) ^ 3 * W := by rw [hBSqEq]; ring
      _ ≤ _ := by
          have : 2 * c' * C * 1 ≤ 2 * c' * C * (C + 4) := by gcongr; omega
          gcongr; omega
  case good =>
    refine SupportRouting.two_stage_address_weight_bound hsum g ((cover _ g).trans
        (SupportRouting.sum_address_weight_eq_weight S)) ?_ hDivSuccLe (n₁ S) (n₂ _ g)
    refine Nat.le_of_mul_le_mul_left (hS.trans ?_) (Nat.two_pow_pos κ)
    calc 2 * W * 2 ^ T ≤ 2 * (2 ^ κ * a') * 2 ^ T := by gcongr
      _ = _ := by ring
  obtain ⟨u, hu⟩ : ∃ u, u = card Kv + T + 1 := ⟨_, rfl⟩
  have u₁ : card Kv + 1 ≤ u := by omega
  have hCardAddLe : card (Option Kv) + k + j + 1 ≤ (C + 4) * u := by
    rw [Fintype.card_option, add_mul]
    have := Nat.le_mul_of_pos_right C (show 0 < u by omega)
    omega
  have u₃ : card Kv + k + κ + 1 ≤ (C + 4) * u := by rw [Fintype.card_option] at hCardAddLe; omega
  have J : ∀ i ≤ 4, ∀ z, z * (j + 1) ^ i * W * u ≤ z * (j + 1) ^ 4 * W * u := fun i hi z => by gcongr
  have s₁ : card Q₁ * (card Kv + 1) ≤ 2 * c * (j + 1) ^ 1 * W * u :=
    (Nat.mul_le_mul hQ₁ u₁).trans_eq (by rw [hb]; ring)
  have s₂ : c * (j + 1) ^ 2 * (2 ^ j * a) * (card (Option Kv) + k + j + 1) ≤ 2 * c * (C + 4) * (j + 1) ^ 2 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hRoundedJ) hCardAddLe).trans_eq (by ring)
  have s₃ : card Q₂ * (card Kv + 1) ≤ 2 * c ^ 2 * (j + 1) ^ 2 * W * u :=
    (Nat.mul_le_mul hQ₂ u₁).trans_eq (by rw [hb]; ring)
  have s₄ : c * (j + 1) ^ 2 * (2 ^ j * (b * a)) * (card (Option Kv) + k + j + 1) ≤
      2 * c ^ 2 * (C + 4) * (j + 1) ^ 3 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN₂) hCardAddLe).trans_eq (by rw [hb]; ring)
  have s₅ : c' * (κ + 1) * (2 ^ κ * (11 * b ^ 2 * a')) * (card Kv + k + κ + 1) ≤
      2 * c' * C * (C + 4) * (j + 1) ^ 3 * W * u :=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right hκ 1)) hN₃) u₃).trans_eq
      (by rw [hBSqEq]; ring)
  rw [← hu]
  refine (Nat.add_le_add (s₁.trans (J 1 (by omega) _)) (Nat.add_le_add (s₂.trans (J 2 (by omega) _))
    (Nat.add_le_add (s₃.trans (J 2 (by omega) _)) (Nat.add_le_add (s₄.trans (J 3 (by omega) _))
    (s₅.trans (J 3 (by omega) _)))))).trans_eq (by ring)

end
end AuxiliaryTheory.SignedSumProduct
