/- Reading edition
Defines approximations of the diagonal indicator on four coordinates by sums of signed
tensor tables up to integers, and shows that hardness at half amplitude implies hardness
at exponentially small amplitude by rescaling.
-/

module

public import Mathlib

@[expose] public section

open UniqueFactorizationMonoid

namespace AuxiliaryTheory

def diagonalIndicator2 (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

structure SignTable (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  table : Fin 4 → Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

noncomputable def SignTable.value2 {N : ℕ} (t : SignTable N) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ hV01, ∑ i₂₃, ∑ cellThree, ∑ indexTwoFour, (t.table 0 (x 0) hV01 cellThree : ℝ) * (t.table 1 (x 1) hV01 indexTwoFour : ℝ) *
    (t.table 2 (x 2) i₂₃ indexTwoFour : ℝ) * (t.table 3 (x 3) i₂₃ cellThree : ℝ)) / 2 ^ t.h

def approxBySignTables (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → SignTable N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * diagonalIndicator2 N x - ∑ j, (t j).value2 x - Z x| ≤ acc

def hardFineApprox : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approxBySignTables N J (1 / 2 ^ (C * N)) (1 / 2 ^ (2 * C * N))

def hardHalfApprox : Prop :=
  ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ (δ * N) →
    ¬ approxBySignTables N J (1 / 2) (1 / 2 ^ (C * N))

theorem approxBySignTables.scale_pow_two {N J : ℕ} {θ acc : ℝ} (k : ℕ) (H : approxBySignTables N J θ acc) :
    approxBySignTables N J (2 ^ k * θ) (2 ^ k * acc) := by
  classical
  obtain ⟨t, Z, hDataZ⟩ := H
  let S : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x => ∑ a, ∑ b, ∑ c, ∑ d,
    ((t j).table 0 (x 0) a c : ℤ) * (t j).table 1 (x 1) a d * (t j).table 2 (x 2) b d *
      (t j).table 3 (x 3) b c
  let t' : Fin J → SignTable N := fun j =>
    if k ≤ (t j).h then { t j with h := (t j).h - k } else { t j with table := fun _ _ _ _ => 0 }
  let W : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x =>
    if k ≤ (t j).h then 0 else S j x * 2 ^ (k - (t j).h)
  have key : ∀ j x, (t' j).value2 x + W j x = 2 ^ k * (t j).value2 x := by
    intro j x
    by_cases hk : k ≤ (t j).h
    · rw [show t' j = { t j with h := (t j).h - k } from if_pos hk]
      simp only [W, if_pos hk, SignTable.value2, Int.cast_zero, add_zero]
      rw [pow_sub₀ _ two_ne_zero hk]
      field_simp
    · rw [show t' j = { t j with table := fun _ _ _ _ => 0 } from if_neg hk]
      simp only [W, if_neg hk, SignTable.value2, S]
      push_cast [SignType.intCast_cast]
      rw [pow_sub₀ _ two_ne_zero (by omega)]
      field_simp
      simp
  refine ⟨t', fun x => 2 ^ k * Z x + ∑ j, W j x, fun x => ?_⟩
  have hs : ∑ j, (t' j).value2 x + ∑ j, (W j x : ℝ) = 2 ^ k * ∑ j, (t j).value2 x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => key j x
  have e : 2 ^ k * θ * diagonalIndicator2 N x - ∑ j, (t' j).value2 x - ((2 ^ k * Z x + ∑ j, W j x : ℤ) : ℝ)
      = 2 ^ k * (θ * diagonalIndicator2 N x - ∑ j, (t j).value2 x - Z x) := by
    push_cast; linear_combination (-1 : ℝ) * hs
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hDataZ x) (by positivity)

theorem approxBySignTables.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : approxBySignTables N J θ acc) : approxBySignTables N J θ acc' :=
  let ⟨t, Z, hDataZ⟩ := H; ⟨t, Z, fun x => (hDataZ x).trans h⟩

theorem hardHalfApprox.implies_hardFineApprox (H : hardHalfApprox) : hardFineApprox := by
  obtain ⟨δ, C, hδ, hN⟩ := H
  refine ⟨δ, C + 1, hδ, (hN.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, h1⟩ J hJ hR
  set m := (C + 1) * N - 1
  have hM : (C + 1) * N = m + 1 := (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C) h1)).symm
  have e : (2 : ℝ) ^ m * (1 / 2 ^ ((C + 1) * N)) = 1 / 2 := by rw [hM, pow_succ]; field_simp
  refine hN J hJ (e ▸ (hR.scale_pow_two m).mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end AuxiliaryTheory
