/- Reading edition
Characterises monic poles by order and leading coefficient, proves closure under products,
powers and division, and extracts a common monic-pole root T with T^j = Y_j from
compatible power relations.
-/

import P.GeometricBounds.S.SaturatedLaurentFiltrations

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.MonicPoleRoots

variable {k : Type} [Field k]

theorem is_monic_pole_iff_order_and_leading_coeff {a : ℕ} {y : k⸨X⸩} :
    IsMonicPole a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have hControl4 : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle hControl4
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem is_monic_pole_mul6 {a b : ℕ} {x y : k⸨X⸩} (hx : IsMonicPole a x) (hy : IsMonicPole b y) : IsMonicPole (a + b) (x * y) := by
  rw [is_monic_pole_iff_order_and_leading_coeff] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, general_type_specialization_of_inputs⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, general_type_specialization_of_inputs, one_mul]

theorem is_monic_pole_pow4 {a : ℕ} {x : k⸨X⸩} (hx : IsMonicPole a x) (n : ℕ) : IsMonicPole (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact is_monic_pole_mul6 ih hx

theorem monic_pole_of_mul {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : IsMonicPole a (y * z)) (hz : IsMonicPole b z) :
    IsMonicPole (a - b) y := by
  rw [is_monic_pole_iff_order_and_leading_coeff] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hZero, hzEq, hz4⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 hZero, hzEq] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, hz4, mul_one] at hxl; exact hxl

theorem eq_one_of_monic_pole_zero_and_pow_eq_one {e : k⸨X⸩} {n : ℕ} (he : IsMonicPole 0 e) (hn : (n : k) ≠ 0) (hPowBound8 : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (is_monic_pole_pow4 he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [hPowBound8, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem exists_common_monic_pole_root {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsMonicPole j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, IsMonicPole 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hYNonneg := hY _ h0
  have hYBound := hY _ h1
  have hYNeZero2 : Y (2 * g) ≠ 0 := (is_monic_pole_iff_order_and_leading_coeff.mp hYNonneg).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with hTDef
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [hTDef, mul_assoc, inv_mul_cancel₀ hYNeZero2, mul_one]
  have hTm : IsMonicPole 1 T := by
    have := monic_pole_of_mul (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ hYBound) hYNonneg
    simpa using this
  have hUpperBound : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ hYNeZero2) this
  have hTCube : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, hUpperBound, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have hTChar : IsMonicPole j (T ^ j) := by simpa using is_monic_pole_pow4 hTm j
  have hTPowNe : T ^ j ≠ 0 := (is_monic_pole_iff_order_and_leading_coeff.mp hTChar).1
  set e := Y j * (T ^ j)⁻¹ with heDef
  have he : e * T ^ j = Y j := by rw [heDef, mul_assoc, inv_mul_cancel₀ hTPowNe, mul_one]
  have hem : IsMonicPole 0 e := by
    have := monic_pole_of_mul (a := j) (b := j) le_rfl (he ▸ hY j hj) hTChar
    simpa using this
  have hPowBound8 : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← hTCube, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (is_monic_pole_iff_order_and_leading_coeff.mp hTm).1)).mp h
  rw [← he, eq_one_of_monic_pole_zero_and_pow_eq_one hem hn hPowBound8, one_mul]

theorem exists_uniformizer_powers_mem {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ IsMonicPole j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, IsMonicPole 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := exists_common_monic_pole_root hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.MonicPoleRoots
