/- Reading edition
For x ≥ 0 and 2nx ≤ 1, proves (1 + x)ⁿ ≤ 1 + 2nx. Bounds lattice point counts in scaled
boxes and extracts a sample from averaged inequalities.
-/

module

public import Mathlib

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging

theorem one_add_pow_le_of_small {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (one_add_pow_le_of_small hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]

theorem add_pow_le_of_small {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (one_add_pow_le_of_small hε n hn) (pow_nonneg hΔ n)

theorem one_sub_mul_pow_le_sub_pow {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n

section Cells
variable {B : Type} [Fintype B] [DecidableEq B]

def gradedFamily (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊

variable {q : B → ℝ} {a Δ : ℝ}

theorem quotient_mem_graded_family_iff (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ gradedFamily q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [gradedFamily, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]

theorem abs_card_ico_ceil_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith

theorem card_box_le (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((gradedFamily q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [gradedFamily, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (abs_card_ico_ceil_sub_le (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]

theorem le_card_box (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((gradedFamily q a Δ).card : ℝ) := by
  rw [gradedFamily, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (abs_card_ico_ceil_sub_le (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells

section SumBounds
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}

theorem exists_le_of_sum_le_mul (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc

theorem exists_ge_of_sum_ge (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end SumBounds

theorem exists_close_with_small_error {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (hEtaLe6 : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLe32 : T₁.card ≤ (1 + η) * V) (hCardGe2 : (1 - η) * V ≤ T₂.card)
    (hLower16 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hUpper25 : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSmall15 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') :
    ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine exists_le_of_sum_le_mul (mul_pos (by linarith) hV) hCardGe2 (by positivity) (hUpper25.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine exists_ge_of_sum_ge ne hCardLe32 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left hLower16 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hEtaMulNonneg : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hEtaMulNonneg
    nlinarith
  have hMLower : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.GradedAveraging
