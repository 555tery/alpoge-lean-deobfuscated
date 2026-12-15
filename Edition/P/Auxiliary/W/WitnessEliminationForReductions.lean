/- Reading edition
Eliminates determined auxiliary variables from translation-invariant size bounds, builds
reductions from uniquely determined lifted witnesses, and proves an arithmetic inequality
combining the resulting size parameters.
-/

module

public import P.Auxiliary.B.BoxBudgetsAndExactReductions
public import P.Auxiliary.S.ScatteringAndWeightClassCompression

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.WeightClassCompression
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

lemma eliminate_determined_variables {T s : ℕ} {ι B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) →
    Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) :=
  translated_mono_congr (translated_sum_aux h) le_rfl fun x => (SignedSumProduct.Carry2.sum_indicator_eq_mul _ (e x)).symm

lemma reduction_of_lifted_witness {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (BinaryVector T → ι → F) →
    LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly}
    {P : (BinaryVector T → ι → F) → Prop} (U : (BinaryVector T → ι → F) → BinaryVector T → A → F) (hA : card A ≤ a)
    (hL : hasSizeWithAdvice s 0 fun x : BinaryVector T → ι ⊕ A → F =>
      indicator2 (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, DependsOnOneCoord (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    ExactReduction s 0 a (fun x => indicator2 (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => IsSign.indicator2 _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, bool_indicator_and, mul_assoc, ← mul_sum]
  rw [sum_indicator_eq_mul_right (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [bool_indicator_of_false h, zero_mul, zero_mul]

lemma combined_size_arith_bound {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have hPowLeFourth : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (hPowLeFourth 1 (by omega)))))
  have hScaledBound := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma pair_consistency_forward_step : ∃ c, ∀ (T W a j k κ : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J]
    [Fintype CodeBit] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card CodeBit + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (Good : (BinaryVector T × Q × J → F) → Prop)
      (Z : (BinaryVector T → Q × J × ComplexSubfield CodeBit Kv → F) → BinaryVector T → Q₁ × J₁ × ComplexSubfield CodeBit Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      (∀ x, Good (fun p => x p.1 (p.2.1, p.2.2, act2)) → flaggedConsistencyProduct (Z x) =
        ∏ g, ∏ q, if InThresholdInterval a κ (wt fun i => x g (q, i, act2)) then pairConsistencyIndicator fun p => x g (q, p) else 1) ∧
      hasTranslationInvariantSize (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card CodeBit + card Kv + k + 1))
        fun x : BinaryVector T → Q × J × ComplexSubfield CodeBit Kv ⊕ Q₁ × J₁ × ComplexSubfield CodeBit Kv → F =>
          indicator2 (Good (fun p => x p.1 (.inl (p.2.1, p.2.2, act2))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := exists_weight_class_compression
  obtain ⟨d, D⟩ := exists_bounded_masked_pushforward
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J CodeBit Kv _ _ _ _ hQ hBound hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, hY, y2, hYAux⟩ := H a j k κ J CodeBit Kv hBound hk a0 hκ
  obtain ⟨Q₁, _, auxData, ν, d1, d2, d3, hDAux⟩ := D T W j κ Q (J₁ × ComplexSubfield CodeBit Kv) hQ hκ hW hW'
  let fl : (BinaryVector T × Q × J → F) → BinaryVector T × Q → F := fun S p =>
      indicator2 (InThresholdInterval a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (BinaryVector T → Q × J × ComplexSubfield CodeBit Kv → F) → BinaryVector T × Q → F := fun x =>
      fl fun p => x p.1 (p.2.1, p.2.2, act2)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => auxData (fl S),
    fun x g p => maskedPushforward (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), hY.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact weightClass_count_bound a0 (by simpa [mul_comm] using hQ) S h
  · rw [flaggedConsistencyProduct, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (prod_scatter_eq (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) pairConsistencyIndicator
        (pairConsistency_eq_one_of_inactive fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : InThresholdInterval a κ (wt fun i => x r.1 (r.2, i, act2))
    · rw [ite_eq_left q, ite_eq_left (bool_indicator_of_true q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (indicator_eq_one_iff.1 o)]
  refine local_rules.mono (eliminate_determined_variables (B := Q × (Unit ⊕ J₁ × ComplexSubfield CodeBit Kv))
      (translated_mono_congr (translated_mul (local_rules.loc (indicator_forall fun q : Q =>
    reindex_vars hYAux (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (translated_comp_coordwise (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) hDAux ?_)) le_rfl
      fun x => by rw [prod_boolIndicator, indicator_mul])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .coord3 _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (ComplexSubfield CodeBit Kv) = 2 + (card CodeBit + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact combined_size_arith_bound hQ (hY.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end AuxiliaryTheory.SignedSumProduct.WeightClassCompression
