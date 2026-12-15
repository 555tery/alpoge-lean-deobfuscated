/- Reading edition
Combines one-step contraction estimates with explicit resource bounds to iterate the
construction, halving the vertex bound at each step while controlling the quadratic bound.
-/

module

public import P.Auxiliary.T.TransferStepComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : GradedFunctionFamily → GadgetParams → ℕ → Prop}

structure IterationConstants (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace IterationConstants
variable {c q C : ℕ} (h : IterationConstants c q C)
include h

lemma twice_pow_le : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma quadratic_cost_le : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma reset_exponent_le : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.twice_pow_le
  omega
lemma val_add_le : c + 8 ≤ C := by
  have := h.reset
  have := h.reset_exponent_le
  omega
lemma constant_pow_pos (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.val_add_le)

lemma load_bound (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.val_add_le]

lemma extended_state_factor_count_le (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.quadratic_cost_le

lemma raised_context_size_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ValueContext (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := pow_mono_exponent h.reset_exponent_le
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [ValueContext.up, ValueContext.budget]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.twice_pow_le

lemma context_capacity_le {z : ℕ} [Fact (2 ≤ z)] (Γ : ValueContext (Fin z) z) : Γ.budget c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (budget_mono hq).trans ((Nat.le_add_right _ _).trans (h.raised_context_size_le Γ))

end IterationConstants

structure IterationBounds (𝒜 : ExpansionContext) (C e I nR K level4 s B : ℕ) (x : ℝ) : Prop where
  hLe13 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  first_effective_companion : C ^ I * level4 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  activeBoolBitCount : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace IterationBounds
variable {𝒜 : ExpansionContext} {c q C e I nR K level4 s B : ℕ} {x : ℝ} (hc : IterationConstants c q C)
  (sd : IterationBounds 𝒜 C e (I + 1) nR K level4 s B x)
include hc sd

omit sd in
lemma index_budget_step (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.extended_state_factor_count_le B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma scaled_parameter_step_le : C ^ I * (c * level4) ≤ C ^ (I + 1) * level4 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.val_add_le

lemma next_load_le : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.load_bound K)

lemma move (s' : ℕ) : StepBudget 𝒜 c nR K level4 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.constant_pow_pos I)
    have := sd.next_load_le hc
    omega
  first_effective_companion := ((Nat.le_mul_of_pos_left _ (hc.constant_pow_pos I)).trans (scaled_parameter_step_le hc)).trans_lt
    (sd.first_effective_companion.trans_le (two_pow_mono (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((index_budget_step hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.budget c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.extended_state_factor_count_le B) (hc.context_capacity_le _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.val_add_le, by omega]
      _ ≤ 𝒜.nb := sd.size
  activeBoolBitCount := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.activeBoolBitCount
    exact ((Nat.le_add_right _ _).trans hc.val_add_le).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma exists_power_series_correction : IterationBounds ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z)
    (c * (K + 1)) (c * level4) s B (x / 2) where
  hLe13 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.hLe13
  load := next_load_le (𝒜 := 𝒜) hc sd
  first_effective_companion := (scaled_parameter_step_le hc).trans_lt sd.first_effective_companion
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.activeBoolBitCount
    linarith [sd.nodes]
  index := (index_budget_step hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.raised_context_size_le _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  activeBoolBitCount := by
    have activeBoolBitCount := sd.activeBoolBitCount
    push_cast at activeBoolBitCount ⊢
    rw [pow_succ] at activeBoolBitCount
    linarith

end IterationBounds

private lemma quadratic_bound_halving {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma transferStep.next_permutation_expansion {c q C e f I : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f)
    (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : IterationConstants c q C) {𝒜 : ExpansionContext} {nR N K level4 s s' B : ℕ} {x : ℝ} (ok :
        𝒜.withinBounds) (hy : 𝒜.satisfiesStageHypotheses hyp)
    (sd : IterationBounds 𝒜 C e (I + 1) nR K level4 s B x) (H : HasPermutationExpansion 𝒜 0 D nR N K level4 (s +
        s' + f) x (((c + 8) * x) ^ 2)) :
    HasPermutationExpansion ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c *
        (K + 1)) (c * level4) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.state_weight_nonneg
  have hLe13 : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.hLe13
  have weight_test_cost_bound : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have hStep := h 𝒜 nR N K level4 (s + s') ((c + 8) * B) x _ ok hy hLe13 (sd.move hc s') weight_test_cost_bound H
  exact (hStep.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (quadratic_bound_halving hl)

lemma transferStep.iterate2 {c q C e f : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : IterationConstants c q C) (I : ℕ) : ∀ (𝒜 : ExpansionContext) (nR N K level4 s B k' : ℕ) (x : ℝ),
        𝒜.withinBounds → 𝒜.satisfiesStageHypotheses hyp →
    k' = 𝒜.k + e * I → IterationBounds 𝒜 C e I nR K level4 s B x → HasPermutationExpansion 𝒜 0 D nR N K level4 (s +
        f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : ValueContext (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      HasPermutationExpansion { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * level4) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K level4 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K level4 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.exists_power_series_correction hc)
      (h.next_permutation_expansion hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (IterationBounds.index_budget_step hc _) ?_ le_rfl
        (IterationBounds.scaled_parameter_step_le hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.raised_context_size_le _)
    · simpa only [mul_one] using IterationBounds.index_budget_step (nR := N) (I := I) (B := B) hc 1

lemma transferStep.exists_iterated_contraction {c e f : ℕ} {l w : ℝ} (h : transferStep hyp D D e l w 0 c f) (hl :
    l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, IteratedContraction hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, IterationConstants c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K level4 s B ok hy hLe13 load first_effective_companion index size activeBoolBitCount H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.iterate2 hl hw hc I 𝒜 nR N K level4 s B _ B ok hy rfl
    ⟨hLe13, load, first_effective_companion, le_rfl, index, size, Nat.cast_le.2 activeBoolBitCount⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.val_add_le

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
