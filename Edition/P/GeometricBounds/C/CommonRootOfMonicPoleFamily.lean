/- Reading edition
Shows that monic pole Laurent series of orders 2g through 4g+1 satisfying consecutive
power relations are powers of a common order-one series, whose high powers lie in the
subalgebra.
-/

import P.GeometricBounds.M.MonicPolesAndCommonRoots

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.CommonRootExtraction

open MonicPoleRoots

variable {k : Type} [Field k]

theorem exists_common_monic_pole_root {g : ℕ} (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsMonicPole j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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
  have hT0 : T ≠ 0 := (is_monic_pole_iff_order_and_leading_coeff.mp hTm).1
  have hUpperBound : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ ⟨le_rfl, by omega⟩
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ hYNeZero2) this
  have hTCube : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, hUpperBound, mul_comm, hT]
  have step : ∀ j, 2 * g + 1 ≤ j → j ≤ 4 * g + 1 → T ^ j = Y j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact hTCube
    | succ j hj ih =>
      intro hj'
      have ih := ih (by omega)
      have hMon := hY (j + 1) ⟨by omega, hj'⟩
      have hTChar : IsMonicPole (j + 1) (T ^ (j + 1)) := by simpa using is_monic_pole_pow4 hTm (j + 1)
      have hTPowNe : T ^ (j + 1) ≠ 0 := pow_ne_zero _ hT0
      set e := Y (j + 1) * (T ^ (j + 1))⁻¹ with heDef
      have he : e * T ^ (j + 1) = Y (j + 1) := by rw [heDef, mul_assoc, inv_mul_cancel₀ hTPowNe, mul_one]
      have hem : IsMonicPole 0 e := by
        have := monic_pole_of_mul (a := j + 1) (b := j + 1) le_rfl (he ▸ hMon) hTChar
        simpa using this
      have hPowBound8 : e ^ j = 1 := by
        have h := hrel j ⟨by omega, by omega⟩
        rw [← he, ← ih, mul_pow, ← pow_mul, ← pow_mul, mul_comm (j + 1) j] at h
        exact (mul_eq_right₀ (pow_ne_zero _ hT0)).mp h
      rw [← he, eq_one_of_monic_pole_zero_and_pow_eq_one hem (hn j (by omega) (by omega)) hPowBound8, one_mul]
  refine ⟨T, hTm, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le hj.1 with h | h
  · rw [← h]; exact hUpperBound
  · exact step j h hj.2

theorem exists_uniformizer_powers_mem {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ∀ n : ℕ, 0 < n → n ≤ 4 * g + 1 → (n : k) ≠ 0)
    (Y : ℕ → k⸨X⸩) (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ IsMonicPole j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g), Y (j + 1) ^ j = Y j ^ (j + 1)) :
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

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.CommonRootExtraction
