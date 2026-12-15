/- Reading edition
Uses smoothness to exclude repeated factors and proves that the ratio of two distinct
fibers of a positive-degree monic polynomial cannot be a cube.
-/

module

public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial

namespace GenericCubicCoverExists

theorem coeff_partial_x (G : BivariateRatPolynomial) (n : ℕ) : (partialX G).coeff n = derivative (G.coeff n) := by
  simp only [partialX, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem partial_x_mul2 (p q : BivariateRatPolynomial) : partialX (p * q) = partialX p * q + p * partialX q := by
  ext1 n
  simp only [coeff_partial_x, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem is_unit_of_sq_dvd_of_smooth {G h : BivariateRatPolynomial} (hs : IsSmoothPlaneCurve G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ partialX (h * h * k) := by
    rw [mul_assoc, partial_x_mul2, partial_x_mul2]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem monic_sub_const_and_nat_degree_eq (f : BivariateRatPolynomial) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem cube_ne_ratio_of_smooth_fiber (f : BivariateRatPolynomial) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : IsSmoothPlaneCurve (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro hWitness
  obtain ⟨ha, hda⟩ := monic_sub_const_and_nat_degree_eq f a hm hd
  obtain ⟨hb, -⟩ := monic_sub_const_and_nat_degree_eq f b hm hd
  set interpolated := f - C (C a)
  set frobeniusPower := f - C (C b)
  have hAux7 : interpolated ≠ 0 := ha.ne_zero
  have hCoeffBound2 : frobeniusPower ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit interpolated := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua hAux7
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ frobeniusPower := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [interpolated, frobeniusPower, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ interpolated := fun h2 =>
    hi.not_isUnit (is_unit_of_sq_dvd_of_smooth hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := BivariateRatPolynomial) v
  have hnNonneg : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have hIotaNe3 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).2 hnNonneg
  have hIotaCoeffNe : ι frobeniusPower ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BivariateRatPolynomial E)).2 hCoeffBound2
  have key : m ^ 3 * frobeniusPower = interpolated * n ^ 3 := by
    apply IsFractionRing.injective BivariateRatPolynomial E
    have e : (algebraMap BivariateRatPolynomial E m / algebraMap BivariateRatPolynomial E n) ^ 3 * ι frobeniusPower = ι interpolated := by
      rw [hWitness, div_mul_cancel₀ _ hIotaCoeffNe]
    simp only [ι] at e hIotaNe3
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hIotaNe3)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [hAux7, hnNonneg] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp hnNonneg).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end GenericCubicCoverExists
end ArithmeticCore.Deduction2.RationalValues2
