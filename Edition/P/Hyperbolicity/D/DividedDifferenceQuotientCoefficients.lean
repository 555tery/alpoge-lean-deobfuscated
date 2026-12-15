/- Reading edition
Defines the coefficients of the divided difference (p(s) − p(r))/(s − r) for a complex
polynomial, recovers p′(r) on the diagonal, and gives a root-weighted sum identity at
roots.
-/

import Mathlib

open Polynomial Finset

namespace ArithmeticCore.Hyperbolic2.baseData21.PairedPointwiseConditionStep.DividedDifferenceCoeffs

def divDiffCoeff (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem sum_divDiffCoeff_mul_pow_eq (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, divDiffCoeff p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [divDiffCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkLeD : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hFilterRange : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, hFilterRange]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sub_mul_sum_divDiffCoeff_eq_eval_sub {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, divDiffCoeff p d j r * s ^ j = p.eval s - p.eval r := by
  rw [sum_divDiffCoeff_mul_pow_eq, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem sum_divDiffCoeff_self_eq_derivative {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, divDiffCoeff p d j r * r ^ j = p.derivative.eval r := by
  rw [sum_divDiffCoeff_mul_pow_eq, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hPowMul : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl hPowMul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem sum_roots_divDiffCoeff_eq_at_root {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (hNonzero : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * divDiffCoeff p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hsMemRoots : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hNonzero).mpr hs)
  rw [Finset.sum_eq_single_of_mem s hsMemRoots, sum_divDiffCoeff_self_eq_derivative hp]
  intro r hr hrs
  have hrRoot : p.IsRoot r := (mem_roots hNonzero).mp (Multiset.mem_toFinset.mp hr)
  have hApplied := sub_mul_sum_divDiffCoeff_eq_eval_sub hp r s
  rw [hs.eq_zero, hrRoot.eq_zero, sub_zero] at hApplied
  rw [(mul_eq_zero.mp hApplied).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end ArithmeticCore.Hyperbolic2.baseData21.PairedPointwiseConditionStep.DividedDifferenceCoeffs
