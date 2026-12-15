/- Reading edition
Gives criteria for a dyadic approximation of an integer function by weighted terms. Splits
scaled sums by exponent ranges, absorbs small and large exponents into error and integer
parts, and shows closure under summation.
-/

module

public import P.Auxiliary.D.DyadicApproximationsBySignNetworksPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion
open SignedSumProduct

variable {X : Type} {a : X → ℤ} {Good IsGrowth : (X → ℤ) → Prop} {J J' lo hi acc z b : ℕ}

theorem HasDyadicApproximation.of_finset_sum {ι : Type} (s : Finset ι) (h0 : Good 0) (hhi : 0 < hi) (hIndexJ : #s ≤ J)
    (t : ι → X → ℤ) (h : ι → ℤ) (E Z : X → ℤ)
    (ht : ∀ j ∈ s, Good (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi)
    (H : ∀ x, (a x : ℚ) = ∑ j ∈ s, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z) :
    HasDyadicApproximation a Good J lo hi acc z := by
  let e : s → Fin J := fun i => Fin.castLE hIndexJ (s.equivFin i)
  have he : Function.Injective e := (Fin.castLE_injective hIndexJ).comp s.equivFin.injective
  refine ⟨Function.extend e (fun i => t i) 0, Function.extend e (fun i => h i) 0, E, Z,
    fun j => ?_, fun x => ?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      simpa [he.extend_apply] using ht i i.2
    · simp [Function.extend_apply' _ _ _ hj, h0, hhi]
  · obtain ⟨H1, H2, MinpolyLiftBound⟩ := H x
    refine ⟨?_, H2, MinpolyLiftBound⟩
    rw [H1, ← sum_coe_sort s]
    congr 2
    refine Fintype.sum_of_injective e he _ _ (fun j hj => ?_) (fun i => ?_)
    · simp [Function.extend_apply' _ _ _ hj]
    · simp [he.extend_apply]

private theorem abs_weighted_sum_le {ι : Type} [Fintype ι] (s : Finset ι) (w : ι → ℝ) (t : ι → ℤ)
    {c B : ℝ} (hc : 0 ≤ c)
    (hw : ∀ j ∈ s, |w j| ≤ c) (hB : ((∑ j, |t j| : ℤ) : ℝ) ≤ B) : |∑ j ∈ s, w j * t j| ≤ c * B := by
  calc |∑ j ∈ s, w j * t j| ≤ ∑ j ∈ s, c * |(t j : ℝ)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _))
    _ ≤ c * B := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun _ _ _ => abs_nonneg _).trans ?_) hc
        exact_mod_cast hB

private theorem pow_mul_sum_div_pow_eq_split (h : Fin J → ℕ) (t : Fin J → ℤ) (lo hi : ℕ) :
    (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / 2 ^ h j =
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j +
        2 ^ hi * ∑ j with h j = 0, (t j : ℝ) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j := by
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  split_ifs <;> first | omega | ring1 | (rw [‹h j = 0›]; ring1)

private theorem truncation_error_and_integer_bound {a Z : ℤ} {t : Fin J → ℤ} {h : Fin J → ℕ} (ha : |a| ≤ 2 ^ b)
    (ht : ∑ j, |t j| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (H : |(1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z| ≤ 1 / 2 ^ (hi + acc + 1)) :
    |(a : ℝ) - ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j -
      2 ^ hi * (Z + ∑ j with h j = 0, t j : ℤ)| ≤ 1 / 2 ^ acc ∧
      |Z + ∑ j with h j = 0, t j| ≤ 2 ^ z := by
  have split := pow_mul_sum_div_pow_eq_split h t lo hi
  have hp : (0 : ℝ) < 2 ^ hi := by positivity
  have hB : ((∑ j, |t j| : ℤ) : ℝ) ≤ 2 ^ b := by exact_mod_cast ht
  have hS := abs_weighted_sum_le (univ.filter fun j => hi + lo < h j)
    (fun j => (2 : ℝ) ^ ((hi : ℤ) - h j)) t (c := 1 / 2 ^ (acc + 1 + b)) (by positivity)
    (fun j hj => by
      rw [abs_of_pos (zpow_pos (by norm_num) _), one_div, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two (by have := (mem_filter.1 hj).2; omega)) hB
  rw [show (1 : ℝ) / 2 ^ (acc + 1 + b) * 2 ^ b = 1 / 2 ^ (acc + 1) by field_simp; ring] at hS
  refine (fun hE => ⟨hE, ?_⟩) ?_
  · rw [show (1 : ℝ) / 2 ^ acc = 2 ^ hi * (1 / 2 ^ (hi + acc + 1)) + 1 / 2 ^ (acc + 1) by
      field_simp; ring]
    calc _ = |2 ^ hi * ((1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z) +
          ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j| := by
          congr 1; push_cast; linear_combination split - (a : ℝ) * mul_one_div_cancel hp.ne'
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (by
          rw [abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left H hp.le) hS)
  · have hM := abs_weighted_sum_le (univ.filter fun j => 0 < h j ∧ h j ≤ hi + lo)
      (fun j => (2 : ℝ) ^ ((hi : ℤ) - h j)) t (c := 2 ^ hi) (by positivity)
      (fun j _ => by
        rw [abs_of_pos (zpow_pos (by norm_num) _), ← zpow_natCast]
        exact zpow_le_zpow_right₀ one_le_two (by omega)) hB
    have hP : (1 : ℝ) ≤ 2 ^ hi := one_le_pow₀ one_le_two
    have hQ : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have hz' : (2 : ℝ) ^ b * 4 ≤ 2 ^ z := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; exact pow_le_pow_right₀ one_le_two hz
    have e := hE.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    suffices hw : |((Z + ∑ j with h j = 0, t j : ℤ) : ℝ)| ≤ 2 ^ z by exact_mod_cast hw
    obtain ⟨e2, hEUpper⟩ := abs_le.1 e
    obtain ⟨a2, a3⟩ := abs_le.1 (show |(a : ℝ)| ≤ 2 ^ b by exact_mod_cast ha)
    obtain ⟨hMLower, hMUpper⟩ := abs_le.1 hM
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hQ),
      mul_nonneg (sub_nonneg.2 hP) (sub_nonneg.2 hz')]

theorem has_dyadic_approx_of_scaled_error {X : Type} {a : X → ℤ} {Good : (X → ℤ) → Prop} (h0 : Good 0)
    {J J' lo hi acc z b : ℕ}
    (hhi : 0 < hi) (t : Fin J → X → ℤ) (ht : ∀ j, Good (t j)) (h : Fin J → ℕ) (Z : X → ℤ)
    (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (hIndexJ : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤
      1 / 2 ^ (hi + acc + 1)) :
    HasDyadicApproximation a Good J' lo hi acc z := by
  obtain ⟨E, hE⟩ : ∃ E : X → ℤ, ∀ x, (E x : ℚ) / 2 ^ lo = a x -
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℚ) ^ ((hi : ℤ) - h j) * t j x -
        2 ^ hi * ((Z x + ∑ j with h j = 0, t j x : ℤ) : ℚ) := by
    refine ⟨fun x => 2 ^ lo * (a x - 2 ^ hi * (Z x + ∑ j with h j = 0, t j x)) -
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, 2 ^ (hi + lo - h j) * t j x, fun x => ?_⟩
    have hs : ∀ j ∈ univ.filter fun j => 0 < h j ∧ h j ≤ hi + lo,
        (2 : ℚ) ^ (hi + lo - h j) * t j x = 2 ^ ((hi : ℤ) - h j) * t j x * 2 ^ lo := fun j hj => by
      rw [mul_right_comm, ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 2; have := (mem_filter.1 hj).2; omega
    rw [div_eq_iff (by positivity)]; push_cast; rw [sum_congr rfl hs, ← sum_mul]; ring
  refine HasDyadicApproximation.of_finset_sum (univ.filter fun j => 0 < h j ∧ h j ≤ hi + lo) h0 hhi
    ((card_filter_le _ _).trans ((card_fin J).trans_le hIndexJ)) t (fun j => (hi : ℤ) - h j) E
    (fun x => Z x + ∑ j with h j = 0, t j x)
    (fun j hj => by have := (mem_filter.1 hj).2; exact ⟨ht j, by omega, by omega⟩) fun x => ?_
  have hBounds := truncation_error_and_integer_bound (hb x).1 (hb x).2 hlo hz (H x)
  refine ⟨by rw [hE x]; ring, ?_, hBounds.2⟩
  rw [hE x, ← Rat.cast_le (K := ℝ)]
  have := hBounds.1
  push_cast at this ⊢
  exact this

theorem HasDyadicApproximation.of_sum_closed {X : Type} {a : X → ℤ} {Good IsGrowth : (X → ℤ) → Prop} {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, Good (t j)) → IsGrowth (∑ j ∈ s, t j))
    (h : HasDyadicApproximation a Good J lo hi acc z) : HasDyadicApproximation a IsGrowth (lo + hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  have hg : ∀ j, (h j + lo).toNat < lo + hi := fun j => by have := (ht j).2; omega
  let g : Fin J → Fin (lo + hi) := fun j => ⟨_, hg j⟩
  refine ⟨fun e => ∑ j with g j = e, t j, fun e => ((e : ℕ) : ℤ) - lo, E, Z,
    fun e => ⟨hsum t _ fun j => (ht j).1, by beta_reduce; omega, by beta_reduce; omega⟩,
    fun x => ?_⟩
  obtain ⟨H1, H2, MinpolyLiftBound⟩ := H x
  refine ⟨?_, H2, MinpolyLiftBound⟩
  rw [H1]; congr 2
  rw [← sum_fiberwise univ g]
  refine sum_congr rfl fun e _ => ?_
  simp only [Finset.sum_apply, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← (mem_filter.1 hj).2]; congr 2
  simp only [g]; have := (ht j).2.1; omega

end AuxiliaryTheory.ProductExpansion
