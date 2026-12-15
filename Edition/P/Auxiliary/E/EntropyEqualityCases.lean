/- Reading edition
Expresses averages over a finite uniform space through empirical probabilities and proves
equality cases of an entropy inequality, showing that matching cross entropy forces the
distribution and that additive joint entropy forces independence.
-/

module

public import P.Auxiliary.F.FiniteUniformEntropyInequalities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.FiniteEntropy
variable {Ω α β : Type*} [Fintype Ω]

private theorem prob_pos_of_mem {p : Ω → Prop} {ω : Ω} (h : p ω) : 0 < prob p := by
  classical
  exact div_pos (by exact_mod_cast Finset.card_pos.2 ⟨ω, by simp [h]⟩)
    (by exact_mod_cast Fintype.card_pos_iff.2 ⟨ω⟩)

private theorem average_eq_sum_fiber_prob_mul (Y : Ω → α) (g : α → ℝ) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω)) / Fintype.card Ω = ∑ a ∈ s, prob (fun ω => Y ω = a) * g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) (fun ω _ => hs ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun ω hω => by rw [(Finset.mem_filter.1 hω).2]]
  simp [prob, div_mul_eq_mul_div]

private theorem sum_prob_eq_one [Nonempty Ω] (Y : Ω → α) {s : Finset α} (hs : ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, prob (fun ω => Y ω = a) = 1 := by
  simpa [Fintype.card_ne_zero] using (average_eq_sum_fiber_prob_mul Y (fun _ => (1 : ℝ)) hs).symm

private theorem mul_log_sub_le_sub_and_eq_imp {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p ∧ (p * (Real.log q - Real.log p) = q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [hq]
  have hq := h hp
  have e : p * (q / p - 1) = q - p := by field_simp
  rw [← Real.log_div hq.ne' hp.ne']
  refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hp.le).trans_eq e,
    fun he => by_contra fun hpq => ?_⟩
  have := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (by positivity)
    fun h1 => hpq ((div_eq_one_iff_eq hp.ne').1 h1).symm) hp
  linarith

theorem prob_eq_of_entropy_eq_crossEntropy [Nonempty Ω] (Y : Ω → α) (q : α → ℝ) (hq : ∀ ω, 0 < q (Y ω))
    (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (h0 : ∀ a ∈ s, 0 ≤ q a) (h1 : ∑ a ∈ s, q a = 1)
    (e : H Y = (∑ ω, -Real.log (q (Y ω))) / Fintype.card Ω) :
    ∀ a ∈ s, prob (fun ω => Y ω = a) = q a := by
  rw [entropy_eq_average_neg_log, average_eq_sum_fiber_prob_mul Y (fun a => -Real.log (prob fun ω => Y ω = a)) hs,
    average_eq_sum_fiber_prob_mul Y (fun a => -Real.log (q a)) hs] at e
  have hpos : ∀ a, 0 < prob (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    obtain ⟨ω, rfl⟩ : ∃ ω, Y ω = a := by
      by_contra! hNonzero
      exact ha.ne' (by simp [prob, hNonzero])
    exact hq ω
  have hm := fun a ha => mul_log_sub_le_sub_and_eq_imp (prob_nonneg fun ω => Y ω = a) (h0 a ha) (hpos a)
  by_contra! ⟨a, ha, hNonzero⟩
  have := Finset.sum_lt_sum (fun a ha => (hm a ha).1)
    ⟨a, ha, (hm a ha).1.lt_of_ne (mt (hm a ha).2 hNonzero)⟩
  simp only [Finset.sum_sub_distrib, mul_sub, h1, sum_prob_eq_one Y hs] at this
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

theorem prob_inter_eq_mul_of_entropy_add {Y : Ω → α} {Z : Ω → β} (h : H (fun ω => (Y ω, Z ω)) = H Y + H Z)
    (a : α) (b : β) :
    prob (fun ω => Y ω = a ∧ Z ω = b) = prob (fun ω => Y ω = a) * prob fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with hOmegaCase | hOmegaCase
  · simp [prob, Fintype.card_eq_zero]
  have hYFiberPos : ∀ ω, 0 < prob fun ω' => Y ω' = Y ω := fun ω => prob_pos_of_mem (ω := ω) rfl
  have hZFiberPos : ∀ ω, 0 < prob fun ω' => Z ω' = Z ω := fun ω => prob_pos_of_mem (ω := ω) rfl
  have hYMemImage : ∀ ω, Y ω ∈ Finset.univ.image Y := by simp
  have mZ : ∀ ω, Z ω ∈ Finset.univ.image Z := by simp
  have key := prob_eq_of_entropy_eq_crossEntropy (fun ω => (Y ω, Z ω))
    (fun x => prob (fun ω => Y ω = x.1) * prob (fun ω => Z ω = x.2)) (fun ω => mul_pos (hYFiberPos ω) (hZFiberPos ω))
    (Finset.univ.image Y ×ˢ Finset.univ.image Z) (fun ω => Finset.mem_product.2 ⟨hYMemImage ω, mZ ω⟩)
    (fun x _ => mul_nonneg (prob_nonneg _) (prob_nonneg _)) ?_ ?_
  · by_cases hab : a ∈ Finset.univ.image Y ∧ b ∈ Finset.univ.image Z
    · rw [← key (a, b) (Finset.mem_product.2 hab)]
      simp
    rcases not_and_or.1 hab with h | h <;> simp_all [prob]
  · rw [Finset.sum_product]
    simp only [← Finset.mul_sum, sum_prob_eq_one Z mZ, mul_one, sum_prob_eq_one Y hYMemImage]
  · rw [h, entropy_eq_average_neg_log Y, entropy_eq_average_neg_log Z, ← add_div, ← Finset.sum_add_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun ω _ => by
      rw [Real.log_mul (hYFiberPos ω).ne' (hZFiberPos ω).ne']
      ring)

end AuxiliaryTheory.FiniteEntropy
