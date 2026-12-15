/- Reading edition
Defines uniform probability, Shannon entropy and conditional entropy for random variables
on a finite sample space, and proves nonnegativity, determination monotonicity,
subadditivity, the log-cardinality bound and a Fano-style error bound.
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

private theorem prob_eq_card_div_card (p : Ω → Prop) [DecidablePred p] :
    prob p = (Finset.univ.filter p).card / Fintype.card Ω := by
  unfold prob; congr

private theorem prob_nonneg_aux (p : Ω → Prop) : 0 ≤ prob p := by
  unfold prob; positivity

private theorem prob_le_one_aux (p : Ω → Prop) : prob p ≤ 1 := by
  unfold prob
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (Nat.cast_nonneg _)

private theorem prob_mono {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : prob p ≤ prob q := by
  classical
  rw [prob_eq_card_div_card, prob_eq_card_div_card]
  gcongr
  exact h _

private theorem prob_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < prob p := by
  classical
  rw [prob_eq_card_div_card]
  apply div_pos
  · exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩
  · exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩

private theorem fiber_prob_pos (Y : Ω → α) (ω : Ω) : 0 < prob fun ω' => Y ω' = Y ω :=
  prob_pos_of_mem (rfl : Y ω = Y ω)

private theorem prob_compl [Nonempty Ω] (p : Ω → Prop) : prob (fun ω => ¬ p ω) = 1 - prob p := by
  classical
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [prob_eq_card_div_card, prob_eq_card_div_card, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc, ← Nat.cast_add,
    add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]

private theorem event_probability_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (p : Ω → Prop) :
    prob (fun ω' => p (e ω')) = prob p := by
  classical
  rw [prob_eq_card_div_card, prob_eq_card_div_card, Fintype.card_congr e, ← Finset.sum_boole, ← Finset.sum_boole]
  rw [Equiv.sum_comp e (fun ω => if p ω then (1 : ℝ) else 0)]

private theorem average_eq_sum_fiber_prob_mul (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, prob (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := Y)
    (fun ω _ => hs ω) (fun ω => g (Y ω)), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prob_eq_card_div_card, Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul]
  ring

private theorem average_ite (p : Ω → Prop) [DecidablePred p] (x y : ℝ) :
    (∑ ω, if p ω then x else y) / Fintype.card Ω = prob p * x + prob (fun ω => ¬ p ω) * y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, prob_eq_card_div_card, prob_eq_card_div_card (fun ω => ¬ p ω),
    nsmul_eq_mul, nsmul_eq_mul]
  ring

private theorem average_const [Nonempty Ω] (c : ℝ) : (∑ _ω : Ω, c) / Fintype.card Ω = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem average_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω) / Fintype.card Ω ≤ (∑ ω, g ω) / Fintype.card Ω := by
  gcongr with ω
  exact h ω

private theorem sum_fiber_prob_le_one (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prob (fun ω => Y ω = a) ≤ 1 := by
  have h := average_eq_sum_fiber_prob_mul Y (fun _ => (1 : ℝ)) hs
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← h]
  exact div_le_one_of_le₀ le_rfl (Nat.cast_nonneg _)

private theorem entropy_eq_average_neg_log_aux (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prob fun ω' => Y ω' = Y ω)) / Fintype.card Ω := by
  classical
  rw [average_eq_sum_fiber_prob_mul Y (fun a => -Real.log (prob fun ω' => Y ω' = a))
    (fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)), H]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog]
  ring

private theorem entropy_of_isEmpty [IsEmpty Ω] (Y : Ω → α) : H Y = 0 := by
  simp [H]

private theorem entropy_le_of_determined_aux {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := by
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux]
  apply average_mono
  intro ω
  exact neg_le_neg (Real.log_le_log (fiber_prob_pos Z ω) (prob_mono fun ω' hZEq => h ω' ω hZEq))

private theorem entropy_le_cross_entropy (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω)) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω := by
  classical
  have ht : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [average_eq_sum_fiber_prob_mul Y (fun a => -Real.log (q a)) ht, H]
  have key : ∀ a ∈ Finset.univ.image Y, Real.negMulLog (prob fun ω => Y ω = a) +
      ((prob fun ω => Y ω = a) - q a) ≤ (prob fun ω => Y ω = a) * -Real.log (q a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    have hp := fiber_prob_pos Y ω
    have hl := Real.log_le_sub_one_of_pos (div_pos (hq ω) hp)
    rw [Real.log_div (hq ω).ne' hp.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    have he : (prob fun ω' => Y ω' = Y ω) * (q (Y ω) / (prob fun ω' => Y ω' = Y ω) - 1) =
        q (Y ω) - prob fun ω' => Y ω' = Y ω := by field_simp
    simp only [Real.negMulLog]
    linarith
  have hsum : ∑ a ∈ Finset.univ.image Y, q a ≤ ∑ a ∈ Finset.univ.image Y,
      prob fun ω => Y ω = a := by
    rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
    · simp
    have h := average_eq_sum_fiber_prob_mul Y (fun _ => (1 : ℝ)) ht
    have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_self hc] at h
    rw [← h]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a ha _ => h0 a ha) h1
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs ω
  have h2 := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h2
  linarith

private theorem conditional_entropy_le_mean_neg_log (Y : Ω → α) (Z : Ω → β) (r : α → β → ℝ)
    (hr : ∀ ω, 0 < r (Y ω) (Z ω)) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a b, 0 ≤ r a b)
    (h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1) :
    conditionalEntropy Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω))) / Fintype.card Ω := by
  classical
  have hZMemImage : ∀ ω, Z ω ∈ Finset.univ.image Z :=
    fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hw : ∑ x ∈ s ×ˢ Finset.univ.image Z, (prob fun ω => Z ω = x.2) * r x.1 x.2 ≤ 1 := by
    rw [Finset.sum_product_right]
    calc ∑ b ∈ Finset.univ.image Z, ∑ a ∈ s, (prob fun ω => Z ω = b) * r a b
        = ∑ b ∈ Finset.univ.image Z, (prob fun ω => Z ω = b) * ∑ a ∈ s, r a b := by
          simp_rw [Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.image Z, prob fun ω => Z ω = b :=
          Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (prob_nonneg_aux _) (h1 b)
      _ ≤ 1 := sum_fiber_prob_le_one Z hZMemImage
  have hg := entropy_le_cross_entropy (fun ω => (Y ω, Z ω)) (fun x => (prob fun ω => Z ω = x.2) * r x.1 x.2)
    (fun ω => mul_pos (fiber_prob_pos Z ω) (hr ω)) (s ×ˢ Finset.univ.image Z)
    (fun ω => Finset.mem_product.2 ⟨hs ω, hZMemImage ω⟩) (fun x _ => mul_nonneg (prob_nonneg_aux _) (h0 _ _)) hw
  have e : ∀ ω, -Real.log ((prob fun ω' => Z ω' = Z ω) * r (Y ω) (Z ω)) =
      -Real.log (prob fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (fiber_prob_pos Z ω).ne' (hr ω).ne']
    ring
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, add_div, ← entropy_eq_average_neg_log_aux Z] at hg
  unfold conditionalEntropy
  linarith

private theorem prediction_error_bound_aux (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
  · simp [conditionalEntropy, entropy_of_isEmpty, prob]
  have omegaWitness : Ω := hPos22.some
  set ε := prob fun ω => Y ω ≠ f (Z ω) with hε
  have hScaled8 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs omegaWitness⟩
  have hε0 : 0 ≤ ε := prob_nonneg_aux _
  have hEpsilonLeOne : ε ≤ 1 := prob_le_one_aux _
  have hn : prob (fun ω => ¬ Y ω = f (Z ω)) = ε := rfl
  have hSuccessProbEq : prob (fun ω => Y ω = f (Z ω)) = 1 - ε := by
    have := prob_compl (fun ω => Y ω = f (Z ω))
    rw [hn] at this
    linarith
  have hq : 0 ≤ ε / s.card := div_nonneg hε0 hScaled8.le
  let r : α → β → ℝ := fun a b => if a = f b then 1 - ε else ε / s.card
  have hr : ∀ ω, 0 < r (Y ω) (Z ω) := by
    intro ω
    by_cases h : Y ω = f (Z ω)
    · simp only [r, h, ↓reduceIte]
      have := prob_pos_of_mem (p := fun ω => Y ω = f (Z ω)) h
      linarith
    · simp only [r, h, ↓reduceIte]
      exact div_pos (prob_pos_of_mem (p := fun ω => Y ω ≠ f (Z ω)) h) hScaled8
  have h0 : ∀ a b, 0 ≤ r a b := by
    intro a b
    simp only [r]
    split_ifs <;> linarith
  have h1 : ∀ b, ∑ a ∈ s, r a b ≤ 1 := by
    intro b
    calc ∑ a ∈ s, r a b ≤ ∑ a ∈ s, ((if a = f b then 1 - ε else 0) + ε / s.card) :=
          Finset.sum_le_sum fun a _ => by simp only [r]; split_ifs <;> linarith
      _ = (if f b ∈ s then 1 - ε else 0) + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul,
            mul_div_cancel₀ _ hScaled8.ne']
      _ ≤ 1 := by split_ifs <;> linarith
  have hm := conditional_entropy_le_mean_neg_log Y Z r hr s hs h0 h1
  have e : ∀ ω, -Real.log (r (Y ω) (Z ω)) =
      if Y ω = f (Z ω) then -Real.log (1 - ε) else -Real.log (ε / s.card) := by
    intro ω
    simp only [r]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, average_ite (fun ω => Y ω = f (Z ω)), hSuccessProbEq, hn] at hm
  refine hm.trans (le_of_eq ?_)
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  by_cases hz : ε = 0
  · simp [hz]
  · rw [Real.log_div hz hScaled8.ne']
    ring

private theorem entropy_le_log_support_card (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with hPos22 | hPos22
  · rw [entropy_of_isEmpty]
    exact Real.log_natCast_nonneg _
  have hScaled8 : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hs hPos22.some⟩
  have h := entropy_le_cross_entropy Y (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) s hs
    (fun _ _ => by positivity)
    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hScaled8.ne']))
  rwa [average_const, one_div, Real.log_inv, neg_neg] at h

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} [∀ i, Fintype (Θ i)]

end jump_iterate_property

theorem conditionalEntropy_le_entropy (Y : Ω → α) (Z : Ω → β) : conditionalEntropy Y Z ≤ H Y := by
  classical
  have hY : ∀ ω, Y ω ∈ Finset.univ.image Y :=
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  have h := conditional_entropy_le_mean_neg_log Y Z (fun a _ => prob fun ω => Y ω = a) (fun ω => fiber_prob_pos Y ω) _ hY
    (fun _ _ => prob_nonneg_aux _) (fun _ => sum_fiber_prob_le_one Y hY)
  rwa [← entropy_eq_average_neg_log_aux Y] at h
theorem conditionalEntropy_le_error_bound [Fintype α] (Y : Ω → α) (Z : Ω → β) (f : β → α) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log (Fintype.card α) := by
  have h := prediction_error_bound_aux Y Z f Finset.univ fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
variable {γ : Type*}
theorem prob_nonneg (p : Ω → Prop) : 0 ≤ prob p := prob_nonneg_aux p
theorem prob_le_one2 (p : Ω → Prop) : prob p ≤ 1 := prob_le_one_aux p
theorem entropy_nonneg (Y : Ω → α) : 0 ≤ H Y := by
  unfold H
  exact Finset.sum_nonneg fun _ _ => Real.negMulLog_nonneg (prob_nonneg_aux _) (prob_le_one_aux _)
theorem entropy_le_of_determined {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' → Y ω = Y ω') :
    H Y ≤ H Z := entropy_le_of_determined_aux h
theorem entropy_eq_of_same_fibers {Y : Ω → α} {Z : Ω → β} (h : ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω') : H Y = H Z :=
  le_antisymm (entropy_le_of_determined_aux fun ω ω' => (h ω ω').1) (entropy_le_of_determined_aux fun ω ω' => (h ω ω').2)
theorem entropy_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (Y : Ω → α) : H (Y ∘ e) = H Y := by
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux, Fintype.card_congr e, ← Equiv.sum_comp e]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  exact congrArg (fun t => -Real.log t) (event_probability_comp_equiv e fun x => Y x = Y (e ω))
theorem entropy_le_log_card [Fintype α] (Y : Ω → α) : H Y ≤ Real.log (Fintype.card α) := by
  have h := entropy_le_log_support_card Y (s := Finset.univ) fun _ => Finset.mem_univ _
  rwa [Finset.card_univ] at h
theorem entropy_eq_average_neg_log (Y : Ω → α) :
    H Y = (∑ ω, -Real.log (prob fun ω' => Y ω' = Y ω)) / Fintype.card Ω := entropy_eq_average_neg_log_aux Y
theorem entropy_eq_log_card_of_uniform [Fintype α] [Nonempty Ω] {Y : Ω → α}
    (h : ∀ a, prob (fun ω => Y ω = a) = 1 / Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [entropy_eq_average_neg_log_aux]
  simp_rw [h, one_div, Real.log_inv, neg_neg]
  exact average_const _
theorem joint_entropy_le_add (Y : Ω → α) (Z : Ω → β) : H (fun ω => (Y ω, Z ω)) ≤ H Y + H Z := by
  have h := conditionalEntropy_le_entropy Y Z
  unfold conditionalEntropy at h
  linarith
theorem joint_entropy_eq_add_of_independent {Y : Ω → α} {Z : Ω → β} (h : ∀ a b, prob (fun ω => Y ω = a ∧ Z ω = b) =
    prob (fun ω => Y ω = a) * prob fun ω => Z ω = b) : H (fun ω => (Y ω, Z ω)) = H Y + H Z := by
  rw [entropy_eq_average_neg_log_aux, entropy_eq_average_neg_log_aux Y, entropy_eq_average_neg_log_aux Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : (prob fun ω' => (Y ω', Z ω') = (Y ω, Z ω)) =
      (prob fun ω' => Y ω' = Y ω) * prob fun ω' => Z ω' = Z ω := by
    rw [← h]
    simp only [Prod.mk.injEq]
  rw [e, Real.log_mul (fiber_prob_pos Y ω).ne' (fiber_prob_pos Z ω).ne']
  ring
theorem prediction_error_bound_on_support (Y : Ω → α) (Z : Ω → β) (f : β → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    conditionalEntropy Y Z ≤ Real.binEntropy (prob fun ω => Y ω ≠ f (Z ω)) +
      (prob fun ω => Y ω ≠ f (Z ω)) * Real.log s.card := prediction_error_bound_aux Y Z f s hs
end FiniteEntropy

end AuxiliaryTheory
