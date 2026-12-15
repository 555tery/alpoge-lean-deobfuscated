/- Reading edition
Splits binary addresses into two nearly equal dimensions and combines two shifted load
estimates to bound every final address weight by 11b²a′.
-/

module

public import P.Auxiliary.W.WeightAdaptiveColoredRouting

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
namespace SupportRouting

def addressWeight {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryVector T × Q → F) (g : BinaryVector T) : ℕ := wt fun q => S (g, q)

lemma sum_address_weight_eq_weight {T : ℕ} {Q : Type} [Fintype Q] (S : BinaryVector T × Q → F) : ∑ g, addressWeight S g = wt S := by
  simp only [addressWeight, wt, card_filter, Fintype.sum_prod_type]

lemma exists_balanced_address_split (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : BinaryVector T₁ → BinaryVector T) (ι₂ :
    BinaryVector T₂ → BinaryVector T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : BinaryVector T → ℕ) (g : BinaryVector T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem scaledGermValuation : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : BinaryVector t → BinaryVector T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (BinaryVector T × Q → F) → Prop) (ν : (BinaryVector T × Q → F) →
        BinaryVector T × Q → BinaryVector T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      HasShiftedRouting (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * addressWeight (maskedPushforward S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, addressWeight S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := patchState
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have hCardEqTwoPow : card (BinaryVector t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, hPSpec⟩ := hc Q Kv (BinaryVector t) j a k hQ hk (hCardEqTwoPow ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (shifted_weight_le_color_sum col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← hCardEqTwoPow]
  refine (sum_le_sum fun d _ => hPSpec (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma two_stage_address_weight_bound {T T₁ T₂ b a a' w : ℕ} {ι₁ : BinaryVector T₁ → BinaryVector T} {ι₂ :
    BinaryVector T₂ → BinaryVector T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : BinaryVector T → ℕ} (g : BinaryVector T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (BinaryVector T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (BinaryVector T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end SupportRouting
end
end AuxiliaryTheory.SignedSumProduct
