/- Reading edition
Shows that applying the twisted derivative to a polynomial with an admissible divisible
expansion of order r yields a divisible expansion of order r − 1, using hᵐ⁺¹ ∣ x implying
hᵐ ∣ ∂x.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem pow_dvd_pderiv_of_pow_succ_dvd {R : Type*} [CommRing R] {h x : MvPolynomial (Fin 2) R} (m : ℕ)
    (hx : h ^ (m + 1) ∣ x) : h ^ m ∣ pderiv 0 x := by
  obtain ⟨e, rfl⟩ := hx
  have : pderiv 0 (h ^ (m + 1) * e) = h ^ m * (h * pderiv 0 e + ((m : MvPolynomial (Fin 2) R) + 1) * pderiv 0 h * e) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  rw [this]
  exact dvd_mul_right _ _

theorem divisible_expansion_twisted_derivative (hReduction29 : TwistedDerivativeLaws) : DivisibleExpansionDerivativeStep := by
  intro p _ a b r h om Q hG hI
  obtain ⟨s, w, n, c, hs, hwCond, hc, hQ⟩ := hI
  obtain ⟨u, v, g, w', -, -, -, hom⟩ := hG
  haveI : DecompositionMonoid (BivariatePolynomial p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (BivariatePolynomial p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (BivariatePolynomial p); exact inferInstance)
  have hL : ∀ f g : AuxiliaryPolynomial2 p, twistedDerivative p b (f * g) = twistedDerivative p b f * g + f * twistedDerivative p b g :=
    fun f g => (hReduction29 p a b 0 f g).2.2.1
  let derivHom : AuxiliaryPolynomial2 p →+ AuxiliaryPolynomial2 p := AddMonoidHom.mk' (twistedDerivative p b) (fun f g => (hReduction29 p a b 0 f g).2.2.2)
  have hDerivC : ∀ x : BivariatePolynomial p, twistedDerivative p b (Polynomial.C x) = Polynomial.C (pderiv 0 x) := by
    intro x
    simp [twistedDerivative, Polynomial.sum_C_index, Polynomial.monomial_zero_left]
  have hN1 : twistedDerivative p b 1 = 0 := by simpa using hDerivC 1
  have hDerivPow : ∀ j : ℕ, twistedDerivative p b (om ^ (j + 1)) = ((j : AuxiliaryPolynomial2 p) + 1) * om ^ j * twistedDerivative p b om := by
    intro j
    induction j with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, hL, ih]
      push_cast
      ring
  set c0 : ℕ → BivariatePolynomial p := fun j => if j ≤ n then c j else 0 with hc0Def
  have hc0Zero : c0 (n + 1) = 0 := by simp [hc0Def]
  have hc0 : ∀ j, h ^ (r - p * j) ∣ c0 j := by
    intro j
    by_cases hj : j ≤ n
    · simp only [hc0Def, hj, if_true]; exact hc j
    · simp only [hc0Def, hj, if_false]; exact dvd_zero _
  have hSumEq : Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
    rw [hQ]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hc0Def, this, if_true]
  have hDerivSum : twistedDerivative p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) =
      ∑ j ∈ Finset.range (n + 1), (Polynomial.C (pderiv 0 (c0 j)) * om ^ j +
        Polynomial.C (c0 (j + 1)) * ((j : AuxiliaryPolynomial2 p) + 1) * om ^ j * twistedDerivative p b om) := by
    change derivHom _ = _
    rw [map_sum]
    simp only [derivHom, AddMonoidHom.mk'_apply, hL, hDerivC]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_range_succ', Finset.sum_range_succ, pow_zero, hN1, hc0Zero]
    simp only [mul_zero, add_zero, map_zero, zero_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hDerivPow]; ring
  refine ⟨s * s, w + w, n, fun j => s * pderiv 0 (c0 j) - pderiv 0 s * c0 j +
    s * (((j : BivariatePolynomial p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)), hs.mul hs, hwCond.mul_left hwCond, ?_, ?_⟩
  · intro j
    refine dvd_add (dvd_sub (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left
      (dvd_trans (pow_dvd_pow h (by omega)) (hc0 j)) _)) ?_
    · by_cases hm : r - p * j = 0
      · rw [show r - 1 - p * j = 0 by omega, pow_zero]; exact one_dvd _
      · apply pow_dvd_pderiv_of_pow_succ_dvd
        rw [show r - 1 - p * j + 1 = r - p * j by omega]
        exact hc0 j
    · have hd : h ^ (r - 1 - p * j) ∣ c0 (j + 1) * h ^ (p - 1) := by
        refine dvd_trans ?_ (mul_dvd_mul_right (hc0 (j + 1)) _)
        rw [← pow_add]
        apply pow_dvd_pow
        rw [mul_add, mul_one]
        generalize p * j = q
        omega
      have e : s * (((j : BivariatePolynomial p) + 1) * c0 (j + 1) * (h ^ (p - 1) * g)) =
          (s * ((j : BivariatePolynomial p) + 1) * g) * (c0 (j + 1) * h ^ (p - 1)) := by ring
      rw [e]
      exact Dvd.dvd.mul_left hd _
  · calc Polynomial.C (s * s) * twistedDerivative p b Q
        = Polynomial.C s * twistedDerivative p b (Polynomial.C s * Q) -
            Polynomial.C (pderiv 0 s) * (Polynomial.C s * Q) := by
          rw [hL, hDerivC, map_mul]; ring
      _ = Polynomial.C s * twistedDerivative p b (∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j) -
            Polynomial.C (pderiv 0 s) * ∑ j ∈ Finset.range (n + 1), Polynomial.C (c0 j) * om ^ j := by
          rw [hSumEq]
      _ = _ := by
          rw [hDerivSum, hom, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_one]
          ring

end ArithmeticCore.Roth2.MonicPolynomialData
