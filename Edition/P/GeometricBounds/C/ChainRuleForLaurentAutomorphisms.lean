/- Reading edition
Proves the Leibniz rule for Laurent derivatives and that a normalized algebra automorphism
satisfies the chain rule, by showing a defect map vanishes on monomials and power series.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.LaurentDerivativeCompatibility
open Genus2

section Ring

variable {R : Type} [CommRing R]

private theorem coeff_derivative10 (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem derivative_single (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [coeff_derivative10, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp
  · rw [if_neg h, if_neg (by omega), mul_zero]

private theorem derivative_single_mul (k : ℤ) (c : R) (g : R⸨X⸩) :
    LaurentSeries.derivative R (single k c * g) =
      single (k - 1) ((k : R) * c) * g + single k c * LaurentSeries.derivative R g := by
  ext n
  rw [HahnSeries.coeff_add, coeff_derivative10, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, coeff_derivative10, show n - (k - 1) = n + 1 - k by ring,
    show n - k + 1 = n + 1 - k by ring]
  push_cast
  ring

private theorem derivative_ofPowerSeries (F : PowerSeries R) :
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R F) = HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative (R := R) F) := by
  ext n
  rw [coeff_derivative10, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy n (-1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), mul_zero]
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [if_neg (by omega), if_neg (by omega), PowerSeries.coeff_derivative,
      show ((k : ℤ) + 1).natAbs = k + 1 by omega, Int.natAbs_natCast]
    push_cast
    ring

private theorem eq_single_order_mul_powerSeriesPart (f : R⸨X⸩) :
    f = single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem derivative_mul4 (f g : R⸨X⸩) :
    LaurentSeries.derivative R (f * g) = LaurentSeries.derivative R f * g + f * LaurentSeries.derivative R g := by
  obtain ⟨a, F, rfl⟩ : ∃ (a : ℤ) (F : PowerSeries R), f = single a 1 * HahnSeries.ofPowerSeries ℤ R F := ⟨_, _, eq_single_order_mul_powerSeriesPart f⟩
  obtain ⟨b, G, rfl⟩ : ∃ (b : ℤ) (G : PowerSeries R), g = single b 1 * HahnSeries.ofPowerSeries ℤ R G := ⟨_, _, eq_single_order_mul_powerSeriesPart g⟩
  have hab : (single a (1 : R) : R⸨X⸩) * single b 1 = single (a + b) 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  have hsum : (single (a + b - 1) (((a + b : ℤ) : R) * 1) : R⸨X⸩) =
      single (a - 1) ((a : R) * 1) * single b 1 + single a 1 * single (b - 1) ((b : R) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, show a - 1 + b = a + b - 1 by ring,
      show a + (b - 1) = a + b - 1 by ring, ← HahnSeries.single_add]
    congr 1
    push_cast
    ring
  have hProdBound : single a (1 : R) * HahnSeries.ofPowerSeries ℤ R F * (single b 1 * HahnSeries.ofPowerSeries ℤ R G) =
      single (a + b) 1 * HahnSeries.ofPowerSeries ℤ R (F * G) := by
    rw [← hab, map_mul]
    ring
  rw [hProdBound, derivative_single_mul, derivative_single_mul, derivative_single_mul, derivative_ofPowerSeries, derivative_ofPowerSeries,
    derivative_ofPowerSeries, Derivation.leibniz, hsum, ← hab, smul_eq_mul, smul_eq_mul, map_add,
    map_mul (HahnSeries.ofPowerSeries ℤ R), map_mul (HahnSeries.ofPowerSeries ℤ R),
    map_mul (HahnSeries.ofPowerSeries ℤ R)]
  ring

end Ring

section Field

variable {E : Type} [Field E]

private theorem coeff_mul_eq_zero_of_lt_add4 {a b : ℤ} {x y : E⸨X⸩} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : ∀ m < a + b, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  obtain ⟨hi, hj, hs⟩ := hij
  have ha : a ≤ ij.1 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hi (hx _ (by omega))
  have hb : b ≤ ij.2 := by
    by_contra h
    exact (HahnSeries.mem_support _ _).1 hj (hy _ (by omega))
  omega

private theorem coeff_derivative_neg_eq_zero {y : E⸨X⸩} (hy : ∀ m < 0, y.coeff m = 0) :
    ∀ m < 0, (LaurentSeries.derivative E y).coeff m = 0 := by
  intro m hm
  rw [coeff_derivative10]
  rcases (show m + 1 < 0 ∨ m + 1 = 0 by omega) with h | h
  · rw [hy _ h, mul_zero]
  · rw [h]
    simp

private def chainRuleDefect2 (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (y : E⸨X⸩) : E⸨X⸩ :=
  LaurentSeries.derivative E (Φ y) - Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1))

variable {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}

private theorem chainDefect_add (x y : E⸨X⸩) : chainRuleDefect2 Φ (x + y) = chainRuleDefect2 Φ x + chainRuleDefect2 Φ y := by
  simp only [chainRuleDefect2, map_add]
  ring

private theorem chainDefect_sum {ι : Type} (s : Finset ι) (t : ι → E⸨X⸩) :
    chainRuleDefect2 Φ (∑ i ∈ s, t i) = ∑ i ∈ s, chainRuleDefect2 Φ (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chainRuleDefect2]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, chainDefect_add, ih]

private theorem chainRuleDefect_mul (x y : E⸨X⸩) : chainRuleDefect2 Φ (x * y) = Φ x * chainRuleDefect2 Φ y + Φ y * chainRuleDefect2 Φ x := by
  simp only [chainRuleDefect2, map_mul, derivative_mul4, map_add]
  ring

private theorem chainDefect_single_zero (c : E) : chainRuleDefect2 Φ (single 0 c) = 0 := by
  rw [chainRuleDefect2, derivative_single, ← algebraMap_eq_single_zero, AlgEquiv.commutes, algebraMap_eq_single_zero,
    derivative_single]
  simp

private theorem chainDefect_X : chainRuleDefect2 Φ (single 1 1) = 0 := by
  rw [chainRuleDefect2, derivative_single]
  simp

private theorem chainDefect_single_nat (k : ℕ) : chainRuleDefect2 Φ (single (k : ℤ) 1) = 0 := by
  induction k with
  | zero => exact chainDefect_single_zero 1
  | succ k ih =>
    rw [show (single ((k + 1 : ℕ) : ℤ) (1 : E) : E⸨X⸩) = single (k : ℤ) 1 * single 1 1 by
      rw [HahnSeries.single_mul_single, mul_one]; push_cast; rfl, chainRuleDefect_mul, ih, chainDefect_X]
    simp

private theorem chainDefect_single (k : ℤ) (c : E) : chainRuleDefect2 Φ (single k c) = 0 := by
  have hk : chainRuleDefect2 Φ (single k 1) = 0 := by
    rcases le_or_gt 0 k with h | h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      exact chainDefect_single_nat n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
      have h1 : (single k (1 : E) : E⸨X⸩) * single (n : ℤ) 1 = single 0 1 := by
        rw [HahnSeries.single_mul_single, mul_one, show k + n = 0 by omega]
      have h2 := congrArg (chainRuleDefect2 Φ) h1
      rw [chainRuleDefect_mul, chainDefect_single_nat, chainDefect_single_zero, mul_zero, zero_add] at h2
      have hNonzero : Φ (single (n : ℤ) 1) ≠ 0 := by
        rw [Ne, map_eq_zero_iff Φ Φ.injective]
        exact HahnSeries.single_ne_zero one_ne_zero
      exact (mul_eq_zero.mp h2).resolve_left hNonzero
  rw [show (single k c : E⸨X⸩) = single 0 c * single k 1 by rw [HahnSeries.single_mul_single, zero_add, mul_one],
    chainRuleDefect_mul, hk, chainDefect_single_zero]
  simp

private theorem powerSeries_split_at (H : PowerSeries E) (N : ℕ) :
    H = ∑ i ∈ Finset.range N, PowerSeries.C (PowerSeries.coeff i H) * PowerSeries.X ^ i +
      PowerSeries.X ^ N * PowerSeries.mk fun i => PowerSeries.coeff (i + N) H := by
  ext m
  rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
  simp only [PowerSeries.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, PowerSeries.coeff_mk]
  by_cases hm : m < N
  · rw [if_pos hm, if_neg (by omega), add_zero]
  · rw [if_neg hm, if_pos (by omega), zero_add, Nat.sub_add_cancel (by omega)]

variable {μ : Eˣ}

private theorem map_coeff_vanish_below (hΦ : IsLeadingScaledAuto μ Φ) {n : ℤ} {y : E⸨X⸩} (hy : ∀ m < n, y.coeff m = 0) :
    ∀ m < n, (Φ y).coeff m = 0 :=
  (hΦ n y hy).1

private theorem chainDefect_powerSeries (hΦ : IsLeadingScaledAuto μ Φ) (H : PowerSeries E) : chainRuleDefect2 Φ (H : E⸨X⸩) = 0 := by
  ext n
  rw [HahnSeries.coeff_zero]
  set N := n.toNat + 1
  set T := PowerSeries.mk fun i => PowerSeries.coeff (i + N) H
  have hsplit := congrArg (fun P : PowerSeries E => (P : E⸨X⸩)) (powerSeries_split_at H N)
  simp only [map_add, map_sum, map_mul, map_pow, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hsplit
  have hneg : ∀ m < 0, (T : E⸨X⸩).coeff m = 0 := fun m hm => by
    rw [PowerSeries.coeff_coe, if_pos hm]
  have hT : ∀ m < 0, (chainRuleDefect2 Φ (T : E⸨X⸩)).coeff m = 0 := by
    intro m hm
    have hIndexJ : ∀ m < 0, (LaurentSeries.derivative E (Φ (single 1 1))).coeff m = 0 := by
      refine coeff_derivative_neg_eq_zero fun m hm => map_coeff_vanish_below hΦ (n := 1) (fun m hm => ?_) m (by omega)
      rw [HahnSeries.coeff_single, if_neg (by omega)]
    have h1 := coeff_derivative_neg_eq_zero (map_coeff_vanish_below hΦ hneg) m hm
    have h2 := coeff_mul_eq_zero_of_lt_add4 (map_coeff_vanish_below hΦ (coeff_derivative_neg_eq_zero hneg)) hIndexJ m (by omega)
    rw [chainRuleDefect2, HahnSeries.coeff_sub, h1, h2, sub_zero]
  have hN : ∀ m < (N : ℤ), (Φ (single (N : ℤ) 1)).coeff m = 0 :=
    map_coeff_vanish_below hΦ fun m hm => by rw [HahnSeries.coeff_single, if_neg (by omega)]
  have hPowBound8 : ∀ k : ℕ, (single (1 : ℤ) (1 : E) : E⸨X⸩) ^ k = single (k : ℤ) 1 := fun k => by
    rw [HahnSeries.single_pow]
    simp
  simp only [hPowBound8] at hsplit
  rw [hsplit, chainDefect_add, chainDefect_sum, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · rw [chainRuleDefect_mul, chainDefect_single, mul_zero, add_zero]
    exact coeff_mul_eq_zero_of_lt_add4 hN hT n (by omega)
  · rw [HahnSeries.C_apply, HahnSeries.single_mul_single, chainDefect_single]

theorem derivative_map_chain_rule {E : Type} [Field E] {μ : Eˣ} {Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩}
    (hΦ : IsLeadingScaledAuto μ Φ) (y : E⸨X⸩) : LaurentSeries.derivative E (Φ y) =
      Φ (LaurentSeries.derivative E y) * LaurentSeries.derivative E (Φ (single 1 1)) := by
  have h : chainRuleDefect2 Φ y = 0 := by
    rw [eq_single_order_mul_powerSeriesPart y, chainRuleDefect_mul, chainDefect_powerSeries hΦ, chainDefect_single]
    simp
  exact sub_eq_zero.mp h

end Field

end ArithmeticCore.MilnorWood2.Approximation3.AuxiliaryBounds3.LaurentDerivativeCompatibility
