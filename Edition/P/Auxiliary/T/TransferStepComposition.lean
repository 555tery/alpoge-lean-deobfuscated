/- Reading edition
Introduces budget conditions and a one-step state transfer predicate with growth
constants, then proves monotonicity facts and that transfers compose when auxiliary
constant inequalities hold.
-/

module

public import P.Auxiliary.E.EqualityLoadNormalizationUnderLifts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

lemma HasPermutationExpansion.mono {𝒜 c nR N K level4 s realBound Φ c' largerRowBound N' K' hSymm6 hX5 Φ'} (h :
    HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) (hc : c ≤ c')
    (hR : nR ≤ largerRowBound) (hN : N ≤ N') (hK : K ≤ K') (hY : level4 ≤ hSymm6) (hX : realBound ≤ hX5) (hΦ : Φ ≤ Φ') :
    HasPermutationExpansion 𝒜 c' D largerRowBound N' K' hSymm6 s hX5 Φ' := by
  obtain ⟨X, _, _, π, Ψ, hSym, ⟨Y, _, e, hECondition, comm⟩, state, hTLe10⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hSym.trans hX, ⟨Y, _, e, hECondition.trans hY, comm⟩, state.mono hc hR hN hK le_rfl,
    hTLe10.trans hΦ⟩

lemma HasPermutationExpansion.state_weight_nonneg {𝒜 c nR N K level4 s realBound Φ} (h :
    HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) : 0 ≤ realBound := by
  obtain ⟨X, _, _, _, _, hSym, _⟩ := h
  exact le_trans (Nat.cast_nonneg _) hSym

lemma HasPermutationExpansion.up {𝒜 c q nR N K level4 s realBound Φ} (h :
    HasPermutationExpansion 𝒜 c D nR N K level4 s realBound Φ) (hK : K < 𝒜.z) (hq : 2 * c + 412 ≤ q) :
    HasPermutationExpansion (𝒜.up q) 0 D nR N K level4 s realBound Φ := by
  obtain ⟨X, _, _, π, Ψ, hSym, sym, state, hTLe10⟩ := h
  exact ⟨X, _, ‹_›, π, Ψ, hSym, sym, state.up hK hq, hTLe10⟩

lemma ExpansionContext.next_next (𝒜 : ExpansionContext) (e e' : ℕ) : (𝒜.next e).next e' = 𝒜.next (e + e') := by
  simp only [ExpansionContext.next, Nat.add_assoc]

structure StepBudget (𝒜 : ExpansionContext) (c nR K level4 s B : ℕ) (realBound : ℝ) : Prop where
  load : c * (K + 1) < 𝒜.z
  first_effective_companion : c * level4 < 2 ^ s
  nodes : realBound ≤ B
  index : nR + c * B * 𝒜.z ≤ 𝒜.nb
  size : c * B * 𝒜.Γ.budget c ≤ 𝒜.nb
  activeBoolBitCount : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ realBound

def transferStep (hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop) (D D' : Type) [Fintype D] [Fintype D'] (e : ℕ) (l w : ℝ)
    (c c' f : ℕ) : Prop :=
  ∀ (𝒜 : ExpansionContext) nR N K level4 s (B : ℕ) (realBound Φ : ℝ), 𝒜.withinBounds → 𝒜.satisfiesStageHypotheses hyp → 𝒜.k + e ≤ 𝒜.km →
    StepBudget 𝒜 c' nR K level4 s B realBound → Φ ≤ B ^ 2 → HasPermutationExpansion 𝒜 c D nR N K level4 (s + f) realBound Φ →
    HasPermutationExpansion (𝒜.next e) c' D' (nR + c' * B * 𝒜.z) (N + c' * B) (c' * (K + 1)) (c' * level4) s (w *
        realBound) (l * Φ + c' * realBound ^ 2)

lemma transfer_iff_forall_step {e l w} : SingleStepContraction hyp D D' e l w ↔ ∀ c, ∃ c' f, transferStep hyp D D' e l w c c' f := by
  refine forall_congr' fun c => exists_congr fun c' => exists_congr fun f => ⟨fun h => ?_, fun h => ?_⟩
  · intro 𝒜 nR N K level4 s B realBound Φ ok hy hk sd hΦ
    exact h 𝒜 nR N K level4 s B realBound Φ ok hy hk sd.load sd.first_effective_companion sd.nodes hΦ sd.index
        sd.size sd.activeBoolBitCount
  · intro 𝒜 nR N K level4 s B realBound Φ ok hy hk h1 h2 h3 hΦ h4 h5 hFinalCondition
    exact h 𝒜 nR N K level4 s B realBound Φ ok hy hk ⟨h1, h2, h3, h4, h5, hFinalCondition⟩ hΦ

namespace StepBudget
variable {𝒜 : ExpansionContext} {t c nR K level4 s s' B : ℕ} {realBound : ℝ}

lemma load_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : c * (K + 1) < 𝒜.z :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.load

lemma levelBound_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : c * level4 < 2 ^ s :=
  (Nat.mul_le_mul_right _ hc).trans_lt h.first_effective_companion

lemma index_le (h : StepBudget 𝒜 t nR K level4 s B realBound) : nR ≤ 𝒜.nb := (Nat.le_add_right _ _).trans h.index

lemma size_le_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) {n : ℕ} (hn : n ≤ t * B) (hc : c ≤ t) :
    n * 𝒜.Γ.budget c ≤ 𝒜.nb := (Nat.mul_le_mul hn (budget_mono hc)).trans h.size

lemma weight_lower_of_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) : (c * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ realBound :=
  (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc)).trans h.activeBoolBitCount

lemma active_bool_bit_count_le (h : StepBudget 𝒜 t nR K level4 s B realBound) (ht : 1 ≤ t) : (𝒜.z * 𝒜.σ₁ : ℝ) ≤ realBound := by
  simpa using h.weight_lower_of_le ht

lemma mono (h : StepBudget 𝒜 t nR K level4 s B realBound) (hc : c ≤ t) (hs : s ≤ s') : StepBudget 𝒜 c nR K level4 s' B realBound where
  load := h.load_of_le hc
  first_effective_companion := (h.levelBound_of_le hc).trans_le (two_pow_mono hs)
  nodes := h.nodes
  index := le_trans (by gcongr) h.index
  size := h.size_le_of_le (by gcongr) hc
  activeBoolBitCount := h.weight_lower_of_le hc

end StepBudget

structure CompositionConstants (l l' w : ℝ) (a b m t : ℕ) : Prop where
  one_le : 1 ≤ m
  hLe11 : l + a ≤ m
  auxiliary_structure_of_components : l' ≤ m
  load : a * b + b ≤ t
  count : a + b * m ≤ t
  hTLe10 : a * m + b ≤ t
  activeBoolBitCount : b ≤ w * t

lemma exists_compositionConstants {l l' w : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 < w) (a b : ℕ) :
    ∃ m t, CompositionConstants l l' w a b m t := by
  obtain ⟨m, hm⟩ := exists_nat_ge (l' + l + a + 1)
  obtain ⟨u, hu⟩ := exists_nat_ge (b / w)
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  refine ⟨m, (a * b + b) + (a + b * m) + (a * m + b) + u, ?_, by linarith, by linarith, by omega, by omega,
    by omega, ?_⟩
  · exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  · rw [div_le_iff₀' hw] at hu
    refine hu.trans (mul_le_mul_of_nonneg_left ?_ hw.le)
    exact_mod_cast Nat.le_add_left _ _

namespace CompositionConstants
variable {l l' w : ℝ} {a b m t : ℕ} (h : CompositionConstants l l' w a b m t)
include h

lemma load_bound (K : ℕ) : b * (a * (K + 1) + 1) ≤ t * (K + 1) :=
  le_trans (by nlinarith) (Nat.mul_le_mul_right _ h.load)

lemma level_mul_le (level4 : ℕ) : b * (a * level4) ≤ t * level4 := by
  rw [← mul_assoc, mul_comm b]
  exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans h.load)

lemma extended_state_factor_count_le (B : ℕ) : a * B + b * (m * B) ≤ t * B := by
  rw [← mul_assoc, ← add_mul]
  exact Nat.mul_le_mul_right _ h.count

lemma index_le (nR B z : ℕ) : nR + a * B * z + b * (m * B) * z ≤ nR + t * B * z := by
  rw [add_assoc, ← add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h.extended_state_factor_count_le B)) _

lemma homogeneous_vanish_of_generic {𝒜 : ExpansionContext} {nR K level4 s B : ℕ} {realBound : ℝ} (sd :
    StepBudget 𝒜 t nR K level4 s B realBound) (e : ℕ) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) (hX : 0 ≤ realBound) :
    StepBudget (𝒜.next e) b (nR + a * B * 𝒜.z) (a * (K + 1)) (a * level4) s (m * B) (w * realBound) where
  load := (h.load_bound K).trans_lt sd.load
  first_effective_companion := (h.level_mul_le level4).trans_lt sd.first_effective_companion
  nodes := ((mul_le_of_le_one_left hX hw).trans sd.nodes).trans
    (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ h.one_le))
  index := (h.index_le nR B 𝒜.z).trans sd.index
  size := sd.size_le_of_le ((Nat.le_add_left _ _).trans (h.extended_state_factor_count_le B)) ((Nat.le_add_left _ _).trans h.load)
  activeBoolBitCount := by
    have activeBoolBitCount := sd.activeBoolBitCount
    push_cast at activeBoolBitCount ⊢
    calc (b : ℝ) * (𝒜.z * 𝒜.σ₁) ≤ w * t * (𝒜.z * 𝒜.σ₁) := mul_le_mul_of_nonneg_right h.activeBoolBitCount (by positivity)
      _ = w * (t * (𝒜.z * 𝒜.σ₁)) := mul_assoc ..
      _ ≤ w * realBound := mul_le_mul_of_nonneg_left activeBoolBitCount hw0

lemma quadratic_cost_le {B : ℕ} {realBound Φ : ℝ} (hl : 0 ≤ l) (hXNonneg3 : 0 ≤ realBound) (hX : realBound ≤ B) (hΦ : Φ ≤ B ^ 2) :
    l * Φ + a * realBound ^ 2 ≤ (m * B : ℕ) ^ 2 := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.one_le
  calc l * Φ + a * realBound ^ 2 ≤ l * B ^ 2 + a * B ^ 2 := by gcongr
    _ = (l + a) * B ^ 2 := by ring
    _ ≤ m ^ 2 * B ^ 2 := by gcongr; exact h.hLe11.trans     (le_self_pow₀ hm two_ne_zero)
    _ = (m * B : ℕ) ^ 2 := by push_cast; ring

lemma potential_compose_le {realBound Φ : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1) (hX : 0 ≤ realBound) :
    l' * (l * Φ + a * realBound ^ 2) + b * (w * realBound) ^ 2 ≤ l' * l * Φ + t * realBound ^ 2 := by
  have hWeightMulXLeX : w * realBound ≤ realBound := mul_le_of_le_one_left hX hw
  have ht : (a * m + b : ℝ) ≤ t := by exact_mod_cast h.hTLe10
  calc l' * (l * Φ + a * realBound ^ 2) + b * (w * realBound) ^ 2 = l' * l * Φ + (a * l' * realBound ^ 2 + b *
      (w * realBound) ^ 2) := by ring
    _ ≤ l' * l * Φ + (a * m * realBound ^ 2 + b * realBound ^ 2) := by gcongr; exact h.auxiliary_structure_of_components
    _ = l' * l * Φ + (a * m + b) * realBound ^ 2 := by ring
    _ ≤ l' * l * Φ + t * realBound ^ 2 := by gcongr

end CompositionConstants

lemma transferStep.refl2 (c : ℕ) : transferStep hyp D D 0 1 1 c (c + 1) 0 := by
  intro 𝒜 nR N K level4 s B realBound Φ _ _ _ _ _ h
  refine h.mono (Nat.le_succ c) (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by nlinarith) (by nlinarith)
    (one_mul _).ge ?_
  rw [one_mul]
  exact le_add_of_nonneg_right (by positivity)

lemma transferStep.trans {e e' c a b m t f g : ℕ} {l l' w w' : ℝ} (h : transferStep hyp D D' e l w c a f)
    (h' : transferStep hyp D' D'' e' l' w' a b g) (hc : CompositionConstants l l' w a b m t) (hl : 0 ≤ l) (hw0 : 0 ≤ w)
    (hw : w ≤ 1) : transferStep hyp D D'' (e + e') (l' * l) (w' * w) c t (g + f) := by
  intro 𝒜 nR N K level4 s B realBound Φ ok hy hk sd hΦ H
  have hX := H.state_weight_nonneg
  have hat : a ≤ t := (Nat.le_add_right _ _).trans hc.count
  have first := h 𝒜 nR N K level4 (s + g) B realBound Φ ok hy (by omega) (sd.mono hat (Nat.le_add_right _ _)) hΦ
    (add_assoc s g f ▸ H)
  have second := h' (𝒜.next e) _ _ _ _ s (m * B) _ _ ok hy (by simpa only [add_assoc] using hk)
    (hc.homogeneous_vanish_of_generic sd e hw0 hw hX) (hc.quadratic_cost_le hl hX sd.nodes hΦ) first
  rw [ExpansionContext.next_next] at second
  exact second.mono ((Nat.le_add_left _ _).trans hc.load) (hc.index_le ..)
    ((add_assoc ..).trans_le (Nat.add_le_add_left (hc.extended_state_factor_count_le B) _)) (hc.load_bound K) (hc.level_mul_le level4)
    (mul_assoc ..).ge (hc.potential_compose_le hw0 hw hX)

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
