/- Reading edition
Combines a Bézout identity with multiplicative and local estimates to bound polynomial
root counts modulo kth powers of squarefree integers.
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateDefinitions
public import P.Arithmetic.R.RootCountsAtPowersOfSquarefreeModuli

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2.ExplicitInequalities2
open Polynomial

namespace SquarefreeModulusRootCountBound

theorem prod_primeFactors_pow_le (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end SquarefreeModulusRootCountBound

open SquarefreePowerRootCountBound SquarefreeModulusRootCountBound in
theorem squarefree_root_count_of_local_bounds (hM : RootCountMultiplicative) (hB : BoundedDerivativeBezout2)
    (hP : PrimeRootCountDegreeBound)
    (hL : PrimePowerRootCountBound) : SquarefreeModulusRootCountBound := by
  classical
  intro f H k hsep hdeg hH hk d hd
  obtain ⟨u, w, D, hD, hDBound2, hBezout⟩ := hB f hsep hdeg H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  set E : ℤ := D * f.leadingCoeff with hEEq2
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with hPDef4
  have hELe : E.natAbs ≤ factorialPowerBound2 f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ factorialPowerBound2 f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [hEEq2, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hPBound3 : ∏ p ∈ P, p ^ k ≤ rootCountFactor f.natDegree H k :=
    (prod_primeFactors_pow_le _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left hELe k)
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      rootCountMod2 f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with hEAuxBound
    · exact (root_count_le_modulus2 f _).trans (Nat.le_mul_of_pos_right _ hdeg)
    · have hNormBound7 : ¬ (p : ℤ) ∣ E := by
        intro h
        exact hEAuxBound (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have hNormComparison : ¬ (p : ℤ) ∣ D := fun h => hNormBound7 (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => hNormBound7 (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D hBezout p hpp hNormComparison k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc rootCountMod2 f (d ^ k) = ∏ p ∈ d.primeFactors, rootCountMod2 f (p ^ k) := by
        rw [hdk, root_count_prod_prime_powers hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ rootCountFactor f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans hPBound3)

end ArithmeticCore.PolynomialValues2.ExplicitInequalities2
