import RationalAbc.Elimination.WittTranslationRepresentation

/-!
# Commutation of Witt coefficient derivatives

Adapted from Project 11, P.M21505:14–24,79–89 and P.M62172:58–60.
Original mathematics: Alpöge–Anonymous–Claude.

Extract coefficients twice from the commutative translation action.
This avoids the finite-dimensional representation for this particular
identity; every expansion used here has finite polynomial support.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
noncomputable section
namespace RationalAbcReading.Elimination

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [Field K] [Infinite K]

private theorem eval_monomial_coefficient (y : WittFamily p ι K)
    (I : WittMultiIndex dep) (a : K) :
    evalWitt K dep y (monomial I a) =
      a * evalWitt K dep y (monomial I 1) := by
  calc
    evalWitt K dep y (monomial I a) =
        evalWitt K dep y (C a * monomial I 1) := by rw [C_mul_monomial, mul_one]
    _ = a * evalWitt K dep y (monomial I 1) := by
      rw [map_mul, aeval_C]
      simp

-- Evaluate the coefficients of the finite increment expansion at x.
theorem eval_mapped_witt_expansion (x y : WittFamily p ι K)
    (Q : WittCoordinatePolynomial K dep) :
    evalWitt K dep y
      (MvPolynomial.map (evalWitt K dep x).toRingHom (expandAtSum p dep K Q)) =
        evalWitt K dep (x + y) Q := by
  classical
  let G := expandAtSum p dep K Q
  have hsum : evalWitt K dep y (MvPolynomial.map (evalWitt K dep x).toRingHom G) =
      ∑ I ∈ G.support, evalWitt K dep x (G.coeff I) *
        evalWitt K dep y (monomial I 1) := by
    conv_lhs => rw [G.as_sum]
    simp only [map_sum, MvPolynomial.map_monomial, RingHom.coe_coe,
      eval_monomial_coefficient]
  rw [hsum]
  exact (evalWitt_add x y Q (s := G.support) (Finset.Subset.refl _)).symm

-- Extract one coefficient after comparing polynomial functions.
theorem wittDerivative_translation_commute (I : WittMultiIndex dep)
    (x : WittFamily p ι K) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K I (wittTranslation x Q) =
      wittTranslation x (wittDerivative p K I Q) := by
  apply witt_evaluation_ext (p := p)
  intro z
  have h : MvPolynomial.map (evalWitt K dep z).toRingHom
      (expandAtSum p dep K (wittTranslation x Q)) =
      MvPolynomial.map (evalWitt K dep (z + x)).toRingHom
        (expandAtSum p dep K Q) := by
    apply witt_evaluation_ext (p := p)
    intro y
    rw [eval_mapped_witt_expansion, eval_mapped_witt_expansion,
      eval_wittTranslation, add_right_comm]
  have hc := congrArg (fun R : WittCoordinatePolynomial K dep => R.coeff I) h
  simp only [MvPolynomial.coeff_map, RingHom.coe_coe, ← wittDerivative_eq_coeff] at hc
  rw [eval_wittTranslation]
  exact hc

-- Translation is the finite Taylor expansion in the increment.
theorem wittTranslation_sum (y : WittFamily p ι K)
    (Q : WittCoordinatePolynomial K dep) :
    wittTranslation y Q =
      ∑ J ∈ (expandAtSum p dep K Q).support,
        evalWitt K dep y (monomial J 1) • wittDerivative p K J Q := by
  apply witt_evaluation_ext (p := p)
  intro z
  rw [eval_wittTranslation, evalWitt_add z y Q (Finset.Subset.refl _), map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

-- A second coefficient extraction yields the operator commutation law.
theorem wittDerivative_commute (I J : WittMultiIndex dep) :
    Commute (wittDerivative p K I) (wittDerivative p K J) := by
  classical
  change wittDerivative p K I * wittDerivative p K J =
    wittDerivative p K J * wittDerivative p K I
  refine LinearMap.ext fun Q => ?_
  change wittDerivative p K I (wittDerivative p K J Q) =
    wittDerivative p K J (wittDerivative p K I Q)
  apply witt_evaluation_ext (p := p)
  intro z
  let G := expandAtSum p dep K Q
  let R : WittCoordinatePolynomial K dep :=
    ∑ L ∈ G.support, monomial L
      (evalWitt K dep z (wittDerivative p K I (wittDerivative p K L Q)))
  have h : R = MvPolynomial.map (evalWitt K dep z).toRingHom
      (expandAtSum p dep K (wittDerivative p K I Q)) := by
    apply witt_evaluation_ext (p := p)
    intro y
    rw [eval_mapped_witt_expansion, ← eval_wittTranslation,
      ← wittDerivative_translation_commute, wittTranslation_sum]
    simp only [R, map_sum, eval_monomial_coefficient, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    exact mul_comm _ _
  have hc := congrArg (fun P : WittCoordinatePolynomial K dep => P.coeff J) h
  simp only [R, MvPolynomial.coeff_sum, coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.coeff_map, RingHom.coe_coe, ← wittDerivative_eq_coeff] at hc
  by_cases hJ : J ∈ G.support
  · simpa [hJ] using hc
  · have hzero : wittDerivative p K J Q = 0 := by
      rw [wittDerivative_eq_coeff]
      exact MvPolynomial.notMem_support_iff.mp hJ
    rw [hzero, map_zero, map_zero]
    simpa [hJ] using hc

end RationalAbcReading.Elimination
