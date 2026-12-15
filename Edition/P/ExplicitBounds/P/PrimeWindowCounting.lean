/- Reading edition
For J ≥ 361², proves that [J¹⁰, 2J¹⁰] contains at least J⁹ primes and shows how the count
yields at least J⁹/2 after removing a sufficiently small exceptional set.
-/

import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.PrimeCoordinates.D.DyadicPrimeCountingLowerBound

noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly

def PrimeWindowCardLower : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → J ^ 9 ≤ (primeDivisors J : ℝ)

def PrimeWindowAvoidsSmallSet : Prop := ∀ J : ℝ, (361 : ℝ) ^ 2 ≤ J → ∀ B : Finset Nat.Primes,
  (B.card : ℝ) ≤ (primeDivisors J : ℝ) / 50 + J ^ 5 → J ^ 9 / 2 ≤ ((scalePrimes J) \ B).card ∧
    ∀ P ∈ scalePrimes J, J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 ∧
      ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ 11 * Real.log J

def PrimeWindowAvoidOfCard : Prop := PrimeWindowCardLower → PrimeWindowAvoidsSmallSet

private theorem window_card_eq (J : ℝ) : (scalePrimes J).card = primeDivisors J :=
  (Finset.card_subtype Nat.Prime _).trans (by simp [primeDivisors, Finset.filter_filter])

private theorem bounds_of_mem2 {J : ℝ} {P : Nat.Primes}
    (hP : P ∈ scalePrimes J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  exact ⟨h₁, Nat.ceil_le.1 h₁, (Nat.le_floor_iff (by positivity)).1 h₂⟩

theorem prime_window_card_lower : PrimeWindowCardLower := by
  intro J hIndexJ
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ (le_trans (by norm_num) hIndexJ)
  set m := ⌊J ^ 10⌋₊
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (by positivity)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hsub : AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling.dyadicPrimes m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_Ioc.1 hq
    have h₁ : (m : ℝ) + 1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq₁
    have h₂ : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq₂
    exact Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), Nat.le_floor (by linarith)⟩
  exact (AuxiliaryTheory.PrimeCoordinates.InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes hIndexJ (by linarith)).trans
    (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem prime_window_avoid_of_card : PrimeWindowAvoidOfCard := by
  intro hW J hIndexJ B hB
  have h₁ : (1 : ℝ) ≤ J := le_trans (by norm_num) hIndexJ
  have hJPowTenPos : (0 : ℝ) < J ^ 10 := by positivity
  refine ⟨?_, fun P hP => ?_⟩
  · have hr : (primeDivisors J : ℝ) ≤ ((scalePrimes J \ B).card : ℝ) + B.card := by
      rw [← window_card_eq]
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have h₄ : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h₁ (by norm_num))
    have h₅ : 3 * J ^ 5 ≤ J ^ 9 :=
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := by gcongr
        _ = J ^ 9 := by ring
    linarith [hW J hIndexJ]
  · obtain ⟨hc, hA, hB₂⟩ := bounds_of_mem2 hP
    refine ⟨hA, hB₂, hc, ?_⟩
    have hl : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log (P : ℕ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log (hJPowTenPos.trans_le hA) hB₂
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul two_ne_zero hJPowTenPos.ne', Real.log_pow]
        push_cast
        ring
      _ ≤ 11 * Real.log J := by linarith

end ArithBounds
