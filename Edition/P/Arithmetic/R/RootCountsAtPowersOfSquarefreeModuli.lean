/- Reading edition
Combines multiplicativity, a Bézout identity and prime-power root bounds to bound roots
modulo dᵏ for squarefree d by a constant times degree^ω(d).
-/

module
public import P.Arithmetic.P.PowerFreeSieveEstimateStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

namespace SquarefreePowerRootCountBound

theorem root_count_one (f : ℤ[X]) : rootCountMod2 f 1 = 1 := by
  simp [rootCountMod2]

theorem root_count_le_modulus2 (f : ℤ[X]) (n : ℕ) : rootCountMod2 f n ≤ n := by
  unfold rootCountMod2
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem root_count_prod_prime_powers (hM : RootCountMultiplicative) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    rootCountMod2 f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, rootCountMod2 f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [root_count_one]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end SquarefreePowerRootCountBound

open SquarefreePowerRootCountBound in
theorem squarefree_power_root_count_bound (hM : RootCountMultiplicative) (hB : IntegralBezoutWithDerivative)
    (hP : PrimeRootCountDegreeBound)
    (hL : PrimePowerRootCountBound) : SquarefreePowerRootCountBound := by
  classical
  intro f k hsep hdeg hk
  obtain ⟨u, w, D, hD, hBezout⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  set E : ℤ := D * f.leadingCoeff with hEEq2
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with hPDef4
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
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
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end ArithmeticCore.PolynomialValues2
