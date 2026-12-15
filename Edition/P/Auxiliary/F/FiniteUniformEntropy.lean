/- Reading edition
Defines entropy and conditional entropy on finite uniform sample spaces and proves
subadditivity, additivity under independence, and bounds in terms of prediction error.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteEntropy
variable {Ω α β : Type*} [Fintype Ω]
open Classical in
def prob (p : Ω → Prop) : ℝ := (Finset.univ.filter p).card / Fintype.card Ω
open Classical in
def H (Y : Ω → α) : ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (prob fun ω => Y ω = a)
def conditionalEntropy (Y : Ω → α) (Z : Ω → β) : ℝ := H (fun ω => (Y ω, Z ω)) - H Z

section jump_iterate_property

private theorem prob_nonneg_aux (p : Ω → Prop) : 0 ≤ prob p := by
  unfold prob; positivity

private theorem prob_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob p ≤ prob q := by
  classical
  unfold prob
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω

private theorem prob_le_one_aux (p : Ω → Prop) : prob p ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)

private theorem card_pos_of_element (ω : Ω) : (0 : ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem prob_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < prob p := by
  unfold prob
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (card_pos_of_element ω)
  simpa using h

private theorem fiber_prob_pos (Y : Ω → α) (ω : Ω) : 0 < prob fun ω' => Y ω' = Y ω :=
  prob_pos_of_mem (ω := ω) rfl

private theorem prob_compl [Nonempty Ω] (p : Ω → Prop) : prob (fun ω => ¬ p ω) = 1 - prob p := by
  classical
  have hN := (card_pos_of_element (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold prob
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr

private theorem sum_fiber_inter_prob (Y : Ω → α) (p : Ω → Prop) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prob (fun ω => Y ω = a ∧ p ω) = prob p := by
  classical
  unfold prob
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]

private theorem sum_fiber_prob_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prob (fun ω => Y ω = a) ≤ 1 := by
  have h := sum_fiber_inter_prob Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ prob_le_one_aux _

private theorem average_eq_sum_fiber_prob_mul (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, prob (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, prob, div_mul_eq_mul_div]

private theorem average_ite (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = prob p * x + prob (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, prob, prob,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr

private theorem average_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hN := (card_pos_of_element (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]

private theorem average_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

private theorem entropy_eq_average_neg_log_aux (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prob fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [average_eq_sum_fiber_prob_mul Y (fun a => -Real.log (prob fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]

private theorem entropy_of_isEmpty [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [entropy_eq_average_neg_log_aux]

private theorem conditionalEntropy_of_isEmpty [IsEmpty Ω] (Y : Ω → α) (Z : Ω → β) : conditionalEntropy Y Z = 0 := by
  simp [conditionalEntropy, entropy_of_isEmpty]

private theorem entropy_le_of_determined_aux {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z := by
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux]
  exact average_mono fun ω => neg_le_neg (Real.log_le_log (fiber_prob_pos Z ω) (prob_mono fun ω' => h ω' ω))

private theorem entropy_le_cross_entropy (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s)
    (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
  · simp [entropy_of_isEmpty]
  have hNegLogBound : ∀ ω, -Real.log (prob fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω)) + q (Y ω) / (prob fun ω' => Y ω' = Y ω) - 1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (fiber_prob_pos Y ω))
    rw [Real.log_div (hq ω).ne' (fiber_prob_pos Y ω).ne'] at h
    linarith
  have hAvgRatioLeOne : (∑ ω, q (Y ω) / prob fun ω' => Y ω' = Y ω) / Fintype.card Ω ≤ 1 := by
    rw [average_eq_sum_fiber_prob_mul Y (fun a => q a / prob fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := average_mono hNegLogBound
  rw [← entropy_eq_average_neg_log_aux, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, average_const] at h
  linarith

private theorem conditionalEntropy_le_cross_entropy (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ) (hr : ∀ ω, 0 < r (Y ω) (Z ω))
    (s : β → Finset α) (hs : ∀ ω, Y ω ∈ s (Z ω)) (h0 : ∀ a b, 0 ≤ r a b) (h1 : ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    conditionalEntropy Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZMemImage : ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e : (Σ _ : β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := entropy_le_cross_entropy (fun ω => (Y ω, Z ω)) (fun x => prob (fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (fiber_prob_pos Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨hZMemImage ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (prob_nonneg_aux _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sum_fiber_prob_le_one Z hZMemImage)
      change ∑ a ∈ s b, prob (fun ω => Z ω = b) * r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (prob_nonneg_aux _) (h1 b))
  have hsplit : ∀ ω, -Real.log (prob (fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (prob fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (fiber_prob_pos Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← entropy_eq_average_neg_log_aux] at h
  rw [conditionalEntropy]
  linarith

private theorem prediction_error_bound_aux (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
  · simp [conditionalEntropy_of_isEmpty, prob]
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := prob fun ω => Y ω ≠ f (Z ω) with hε
  have hε0 : 0 ≤ ε := prob_nonneg_aux _
  have hEpsilonLeOne : ε ≤ 1 := prob_le_one_aux _
  have hright : prob (fun ω => ¬ Y ω ≠ f (Z ω)) = 1 - ε := prob_compl _
  have h := conditionalEntropy_le_cross_entropy Y Z (fun a b => if a ≠ f b then ε / s.card else 1 - ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (prob_pos_of_mem (ω := ω) hω) hk
      · exact hright ▸ prob_pos_of_mem (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 hEpsilonLeOne])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hFilterNeCard : ((s.filter fun a => a ≠ f b).card : ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have hFilterEqCard : ((s.filter fun a => ¬ a ≠ f b).card : ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right hFilterNeCard (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right hFilterEqCard (sub_nonneg.2 hEpsilonLeOne)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [average_ite, hright, ← hε] at h
  have hLogDivExpand : ε * -Real.log (ε / s.card) = ε * -Real.log ε + ε * Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem entropy_le_log_support_card (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) : H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
  · simpa only [entropy_of_isEmpty] using Real.log_natCast_nonneg s.card
  have hk : (0 : ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := entropy_le_cross_entropy Y (fun _ => (s.card : ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [average_const, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end jump_iterate_property

theorem conditionalEntropy_le_entropy (Y : Ω → α) (Z : Ω → β) : conditionalEntropy Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [entropy_eq_average_neg_log_aux]
  exact conditionalEntropy_le_cross_entropy Y Z (fun a _ => prob fun ω => Y ω = a) (fiber_prob_pos Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => prob_nonneg_aux _) fun _ => sum_fiber_prob_le_one Y hY
theorem conditionalEntropy_le_error_bound [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) :=
  prediction_error_bound_aux Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ : Type*}
theorem prob_nonneg (p : Ω → Prop) : 0 ≤ prob p := prob_nonneg_aux p
theorem prob_le_one2 (p : Ω → Prop) : prob p ≤ 1 := prob_le_one_aux p
theorem entropy_nonneg (Y : Ω → α) : 0 ≤ H Y := by
  rw [entropy_eq_average_neg_log_aux]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (prob_nonneg _) (prob_le_one2 _)))
    (Nat.cast_nonneg _)
theorem entropy_le_of_determined {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') : H Y ≤ H Z :=
  entropy_le_of_determined_aux h
theorem entropy_eq_of_same_fibers {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_le_of_determined fun ω ω' => (h ω ω').1) (entropy_le_of_determined fun ω ω' => (h ω ω').2)
theorem entropy_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  classical
  have hpr : ∀ p : Ω → Prop, prob (fun ω' => p (e ω')) = prob p := fun p => by
    unfold prob
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
theorem entropy_le_log_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) :=
  entropy_le_log_support_card Y fun _ => Finset.mem_univ _
theorem entropy_eq_average_neg_log (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prob fun ω' => Y ω' = Y ω)) / Fintype.card Ω := entropy_eq_average_neg_log_aux Y
theorem entropy_eq_log_card_of_uniform [Fintype α] [Nonempty Ω] {Y : Ω → α} (h : ∀ a, prob (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_eq_average_neg_log_aux]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact average_const _
theorem joint_entropy_le_add (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have := conditionalEntropy_le_entropy Y Z
  rw [conditionalEntropy] at this; linarith
theorem joint_entropy_eq_add_of_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, prob (fun ω => Y ω = a ∧ Z ω = b) =
    prob (fun ω => Y ω = a) * prob fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux Y, entropy_eq_average_neg_log_aux Z,
      ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (fiber_prob_pos Y ω).ne' (fiber_prob_pos Z ω).ne', neg_add]
theorem prediction_error_bound_on_support (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := prediction_error_bound_aux Y Z f s hs
end FiniteEntropy

end AuxiliaryTheory
