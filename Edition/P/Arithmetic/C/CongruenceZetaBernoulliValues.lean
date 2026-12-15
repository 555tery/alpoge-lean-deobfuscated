/- Reading edition
Evaluates the sum of n⁻ᵏ over integers n in a residue class mod p as a finite character
sum of Bernoulli polynomial values, using Fourier expansions of Bernoulli functions.
-/

module
public import P.Arithmetic.L.LevelPEisensteinQExpansion
import Mathlib.NumberTheory.ZetaValues

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real Complex

private lemma indicator_eq_character_average (p : ℕ) [NeZero p] (b : ZMod p) (n : ℤ) :
    (if (n : ZMod p) = b then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ s : ZMod p, ZMod.stdAddChar (-(b * s)) * ZMod.stdAddChar (s * (n : ZMod p)) := by
  have hsum : ∑ s : ZMod p, ZMod.stdAddChar (-(b * s)) * ZMod.stdAddChar (s * (n : ZMod p)) =
      ∑ s : ZMod p, ZMod.stdAddChar (s * ((n : ZMod p) - b)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← AddChar.map_add_eq_mul]
    ring_nf
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [hsum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  simp only [sub_eq_zero]
  split_ifs <;> simp [hp]

private lemma stdAddChar_eq_fourier (p : ℕ) [NeZero p] (s : ZMod p) (m : ℤ) :
    ZMod.stdAddChar (s * (m : ZMod p)) = fourier m (((s.val : ℝ) / p : ℝ) : UnitAddCircle) := by
  have hs : s * (m : ZMod p) = (((s.val : ℤ) * m : ℤ) : ZMod p) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hs, ZMod.stdAddChar_coe, fourier_coe_apply]
  congr 1
  push_cast
  ring

private lemma bernoulliFun_rat_cast (k : ℕ) (q : ℚ) :
    ((bernoulliFun k (q : ℝ) : ℝ) : ℂ) = (((Polynomial.bernoulli k).eval q : ℚ) : ℂ) := by
  rw [bernoulliFun, Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℝ) q, Polynomial.eval₂_at_apply,
    eq_ratCast, Complex.ofReal_ratCast]

private lemma hasSum_twisted_bernoulli (p k : ℕ) [NeZero p] (hk : 2 ≤ k) (s : ZMod p) :
    HasSum (fun m : ℕ => ((m : ℂ) ^ k)⁻¹ * (ZMod.stdAddChar (s * ((m : ℤ) : ZMod p)) +
        (-1) ^ k * ZMod.stdAddChar (s * ((-(m : ℤ) : ℤ) : ZMod p))))
      (-(2 * π * I) ^ k / k.factorial *
        (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hx : (s.val : ℝ) / p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast (ZMod.val_lt s).le)⟩
  have h := hasSum_one_div_nat_pow_mul_fourier hk hx
  have hq : ((bernoulliFun k ((s.val : ℝ) / p) : ℝ) : ℂ) =
      (((Polynomial.bernoulli k).eval ((s.val : ℚ) / p) : ℚ) : ℂ) := by
    rw [← bernoulliFun_rat_cast]
    push_cast
    rfl
  rw [hq] at h
  convert h using 2 with m
  rw [stdAddChar_eq_fourier, stdAddChar_eq_fourier, one_div]

private lemma summable_congruence_inv_pow (p k : ℕ) (hk : 2 ≤ k) (b : ZMod p) :
    Summable (fun n : ℤ => if (n : ZMod p) = b then ((n : ℂ) ^ k)⁻¹ else 0) := by
  have hs : Summable (fun n : ℤ => |1 / (n : ℝ) ^ k|) :=
    summable_abs_iff.mpr (Real.summable_one_div_int_pow.mpr (by omega))
  refine Summable.of_norm_bounded hs fun n => ?_
  split_ifs
  · simp [abs_pow]
  · simp

public theorem congruence_zeta_bernoulli : HurwitzBernoulliValue := by
  intro p k _ b hk
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hkReal : k ≠ 0 := by omega
  have hF0 : (if ((0 : ℤ) : ZMod p) = b then (((0 : ℤ) : ℂ) ^ k)⁻¹ else 0) = 0 := by
    simp [zero_pow hkReal]
  have hFn : ∀ n : ℤ, (if (n : ZMod p) = b then ((n : ℂ) ^ k)⁻¹ else 0) = (p : ℂ)⁻¹ * ∑ s : ZMod p,
      ZMod.stdAddChar (-(b * s)) * ZMod.stdAddChar (s * (n : ZMod p)) * ((n : ℂ) ^ k)⁻¹ := by
    intro n
    have h := congrArg (· * ((n : ℂ) ^ k)⁻¹) (indicator_eq_character_average p b n)
    simp only [ite_mul, one_mul, zero_mul] at h
    rw [h, mul_assoc, Finset.sum_mul]
  have hA := (summable_congruence_inv_pow p k hk b).hasSum.nat_add_neg
  rw [hF0, add_zero] at hA
  have hB := hasSum_sum fun s (_ : s ∈ (Finset.univ : Finset (ZMod p))) =>
    (hasSum_twisted_bernoulli p k hk s).mul_left ((p : ℂ)⁻¹ * ZMod.stdAddChar (-(b * s)))
  refine hA.unique ?_
  convert hB using 1
  · funext m
    rw [hFn, hFn, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hneg : (((-(m : ℤ) : ℤ) : ℂ) ^ k)⁻¹ = (-1) ^ k * ((m : ℂ) ^ k)⁻¹ := by
      push_cast
      rw [neg_pow, mul_inv, ← inv_pow, inv_neg_one]
    rw [hneg]
    push_cast
    ring
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring

end ArithmeticCore.ExtendedVars.RationalPlaces
