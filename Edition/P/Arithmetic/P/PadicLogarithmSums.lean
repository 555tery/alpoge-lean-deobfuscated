/- Reading edition
Shows a nonzero rational has finitely many nonzero p-adic valuations and that the sum of
valuation times log p equals log |r|, then derives additivity of class-restricted sums.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly
public import P.Auxiliary.L.LogarithmicPrimeFactorization

@[expose] public section

namespace ArithmeticCore.UniformSelection.HasSmallRelation3

namespace PadicLogSum

theorem finite_padicValRat_ne_zero {r : ℚ} (hr : r ≠ 0) :
    {q : Nat.Primes | padicValRat q r ≠ 0}.Finite := by
  have hNumDenNe : r.num.natAbs * r.den ≠ 0 := mul_ne_zero (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) r.den_nz
  have hfin : {n : ℕ | n ∣ r.num.natAbs * r.den}.Finite :=
    (Nat.divisors (r.num.natAbs * r.den)).finite_toSet.subset fun n hn => Nat.mem_divisors.2 ⟨hn, hNumDenNe⟩
  refine (hfin.preimage Subtype.val_injective.injOn).subset fun q hq => ?_
  by_contra h
  apply hq
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at h
  have h1 : ¬ ((q : ℕ) : ℤ) ∣ r.num := fun hd => h (dvd_mul_of_dvd_left (Int.natCast_dvd.1 hd) _)
  have h2 : ¬ (q : ℕ) ∣ r.den := fun hd => h (dvd_mul_of_dvd_right hd _)
  rw [padicValRat, padicValInt.eq_zero_of_not_dvd h1, padicValNat.eq_zero_of_not_dvd h2]
  simp

theorem hasSum_padicValRat_log {r : ℚ} (hr : r ≠ 0) :
    HasSum (fun q : Nat.Primes => (padicValRat q r : ℝ) * Real.log (q : ℕ)) (Real.log |(r : ℝ)|) := by
  have h := (AuxiliaryTheory.hasSum_log_mul_padicValInt r.num).sub (AuxiliaryTheory.hasSum_log_mul_padicValInt (r.den : ℤ))
  have hnum : (r.num : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have hden : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  have hLogRat : Real.log |(r : ℝ)| = Real.log |(r.num : ℝ)| - Real.log |((r.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (abs_ne_zero.2 hnum) (abs_ne_zero.2 hden)]
    push_cast
    rfl
  rw [hLogRat]
  refine h.congr_fun fun q => ?_
  rw [padicValRat, padicValInt.of_nat, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  ring

end PadicLogSum

open PadicLogSum in
theorem prime_valuation_sum_scaling : PrimeValuationSumScaling := by
  intro φ _ cls x y hx hy
  have hg : (Function.support fun q : Nat.Primes => (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)).Finite := by
    refine (Set.finite_iUnion fun f => finite_padicValRat_ne_zero (hx f)).subset fun q hq => ?_
    refine Set.mem_iUnion.2 ⟨cls q, show padicValRat q (x (cls q)) ≠ 0 from fun h => hq ?_⟩
    simp [h]
  have hh : (Function.support fun q : Nat.Primes => (padicValRat q y : ℝ) * Real.log (q : ℕ)).Finite :=
    (finite_padicValRat_ne_zero hy).subset fun q hq h => hq (by simp [h])
  have hsplit : ∀ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
      (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ) + (padicValRat q y : ℝ) * Real.log (q : ℕ) := by
    intro q
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicValRat.mul (hx _) hy]
    push_cast
    ring
  have hy' := (hasSum_padicValRat_log hy).tsum_eq
  rw [tsum_eq_finsum hh] at hy'
  rw [finsum_congr hsplit, finsum_add_distrib hg hh, hy']

end ArithmeticCore.UniformSelection.HasSmallRelation3
