/- Reading edition
Uses the assumed valuation criterion to characterize weighted tuple bounds by integrality
and minimal polynomial degrees, bound traces, and cancel powers of a linear prime.
-/

import P.Hyperbolicity.W.WeightedTupleAndSectionArithmetic
import P.Hyperbolicity.I.IntegralScalingAndTraceDenominators

open ArithmeticCore.Hyperbolic2 MvPolynomial

namespace ArithmeticCore.Hyperbolic2.TraceSectionBounds

variable {k K F : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {ξ : Fin n → K}
  [Algebra (MvPolynomial (Fin n) k) K]

theorem algebra_map_injective_of_independent (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Function.Injective (algebraMap (MvPolynomial (Fin n) k) K) := by
  intro p q h
  rw [hφ, hφ] at h
  exact (algebraicIndependent_iff_injective_aeval.1 hξ) h

theorem torsion_free_of_independent (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) :
    Module.IsTorsionFree (MvPolynomial (Fin n) k) K :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebra_map_injective_of_independent hξ hφ)

theorem fraction_value_eq_aeval (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) (w : K)
    (Q : Polynomial (MvPolynomial (Fin n) k)) : evalPolynomialAtParams ξ w Q = Polynomial.aeval w Q := by
  have e : (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom =
      algebraMap (MvPolynomial (Fin n) k) K := RingHom.ext fun p => (hφ p).symm
  rw [evalPolynomialAtParams, e, Polynomial.aeval_def]

theorem total_degree_pow_of_ne_zero {l : MvPolynomial (Fin n) k} (hl : l ≠ 0) (N : ℕ) :
    (l ^ N).totalDegree = N * l.totalDegree := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hl) hl, ih]
    ring

theorem integral_and_bounded_of_tuple_bound (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : Dominated k ξ J w) : IsIntegral (MvPolynomial (Fin n) k) w ∧
      ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
        J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r) := by
  have := torsion_free_of_independent hξ hφ
  obtain ⟨Q, hQNonzero, hQi, hQDegree, hQb⟩ := (terminalInput2 k K n J ξ w hξ).1 h
  rw [fraction_value_eq_aeval hφ] at hQDegree
  have hw : IsIntegral (MvPolynomial (Fin n) k) w := ⟨Q, hQNonzero, hQDegree⟩
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hw hQDegree
  have hcu : IsUnit c := (hQi.isUnit_or_isUnit hc).resolve_left (minpoly.not_isUnit _ _)
  have hQ : minpoly (MvPolynomial (Fin n) k) w = Q :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hw) hQNonzero
      ⟨hcu.unit, by rw [IsUnit.unit_spec]; exact hc.symm⟩
  rw [hQ]
  exact ⟨hw, hQb⟩

theorem tuple_bound_of_integral_and_bounded (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w)
    (h : ∀ r, ((minpoly (MvPolynomial (Fin n) k) w).coeff r).totalDegree ≤
      J * ((minpoly (MvPolynomial (Fin n) k) w).natDegree - r)) : Dominated k ξ J w := by
  have := torsion_free_of_independent hξ hφ
  refine (terminalInput2 k K n J ξ w hξ).2 ⟨minpoly _ w, minpoly.monic hw,
    (minpoly.prime_of_isIntegrallyClosed hw).irreducible, ?_, h⟩
  rw [fraction_value_eq_aeval hφ]
  exact minpoly.aeval _ w

theorem exists_tuple_bound_of_integral (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {w : K}
    (hw : IsIntegral (MvPolynomial (Fin n) k) w) : ∃ J, Dominated k ξ J w := by
  set q := minpoly (MvPolynomial (Fin n) k) w with hq
  refine ⟨(Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree,
    tuple_bound_of_integral_and_bounded terminalInput2 hξ hφ hw fun r => ?_⟩
  rw [← hq]
  rcases lt_or_ge r q.natDegree with hr | hr
  · calc (q.coeff r).totalDegree
        ≤ (Finset.range (q.natDegree + 1)).sup fun r => (q.coeff r).totalDegree :=
          Finset.le_sup (f := fun r => (q.coeff r).totalDegree) (Finset.mem_range.2 (by omega))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  · rcases hr.eq_or_lt with hr | hr
    · rw [← hr, Polynomial.coeff_natDegree, (minpoly.monic hw).leadingCoeff]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr]
      simp

variable [Field F] [Algebra (MvPolynomial (Fin n) k) F] [IsFractionRing (MvPolynomial (Fin n) k) F]
  [Algebra F K] [IsScalarTower (MvPolynomial (Fin n) k) F K] [FiniteDimensional F K]

theorem exists_trace_poly_of_tuple_bound (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {J : ℕ} {w : K}
    (h : Dominated k ξ J w) : ∃ p : MvPolynomial (Fin n) k, p.totalDegree ≤ J ∧
      Algebra.trace F K w = algebraMap (MvPolynomial (Fin n) k) F p := by
  obtain ⟨hw, hb⟩ := integral_and_bounded_of_tuple_bound terminalInput2 hξ hφ h
  obtain ⟨N, hN⟩ := trace_eq_nat_mul_neg_next_coeff (F := F) hw
  refine ⟨(N : MvPolynomial (Fin n) k) * -(minpoly (MvPolynomial (Fin n) k) w).nextCoeff, ?_, hN⟩
  have hnc : (minpoly (MvPolynomial (Fin n) k) w).nextCoeff.totalDegree ≤ J := by
    rw [Polynomial.nextCoeff]
    split_ifs with h0
    · simp
    · have h1 := hb ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1)
      rwa [show (minpoly (MvPolynomial (Fin n) k) w).natDegree -
        ((minpoly (MvPolynomial (Fin n) k) w).natDegree - 1) = 1 by omega, mul_one] at h1
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_natCast (C : k →+* MvPolynomial (Fin n) k) N, totalDegree_C, totalDegree_neg, zero_add]
  exact hnc

include F in
theorem tuple_bound_of_linear_prime_pow_mul (terminalInput2 : DominationIffBoundedMonicRelation) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin n) k) K p = aeval ξ p) {l g : MvPolynomial (Fin n) k}
    (hl : Prime l) (hDegOne2 : l.totalDegree = 1) (hlg : ¬ l ∣ g) {J i : ℕ} {u : K}
    (hw : Dominated k ξ (J + i) (algebraMap (MvPolynomial (Fin n) k) K l ^ i * u))
    (hg : IsIntegral (MvPolynomial (Fin n) k) (algebraMap (MvPolynomial (Fin n) k) K g * u)) :
    Dominated k ξ J u := by
  obtain ⟨hwi, hwb⟩ := integral_and_bounded_of_tuple_bound terminalInput2 hξ hφ hw
  obtain ⟨hu, hIntegral, hMinpolyDvd⟩ := integral_and_minpoly_of_two_multiples (F := F) hl hlg hwi hg
  refine tuple_bound_of_integral_and_bounded terminalInput2 hξ hφ hu fun r => ?_
  by_cases hc : (minpoly (MvPolynomial (Fin n) k) u).coeff r = 0
  · rw [hc]
    simp
  have h1 := hwb r
  rw [← hMinpolyDvd r, ← hIntegral, totalDegree_mul_of_isDomain hc (pow_ne_zero _ hl.ne_zero),
    total_degree_pow_of_ne_zero hl.ne_zero, hDegOne2, mul_one, add_mul] at h1
  linarith

end ArithmeticCore.Hyperbolic2.TraceSectionBounds
