/- Reading edition
Proves that if a nonzero r is not integral over R, then r⁻¹ is not a unit in R[r⁻¹], since
invertibility would make r integral via polynomial reflection.
-/

module
public import P.AbelianHeights.A.AnalyticIntegralityCriteria

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial

private lemma reflect_degree_lt_succ {R : Type} [CommRing R] (p : R[X]) {n : ℕ}
    (hp : p.natDegree ≤ n) : (reflect n p).degree < ↑(n + 1) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_reflect, revAt_eq_self_of_lt (by omega)]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma isIntegral_of_mem_adjoin_inv {R K : Type} [CommRing R] [Field K] [Algebra R K]
    {r : K} (hr : r ≠ 0) (hmem : r ∈ Algebra.adjoin R ({r⁻¹} : Set K)) : IsIntegral R r := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hp' : aeval r⁻¹ p = r := hp
  let _ : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr)
  have hrefl := eval₂_reflect_mul_pow (algebraMap R K) r⁻¹ p.natDegree p le_rfl
  rw [invOf_eq_inv, inv_inv] at hrefl
  refine ⟨X ^ (p.natDegree + 1) - reflect p.natDegree p,
    monic_X_pow_sub (reflect_degree_lt_succ p le_rfl), ?_⟩
  have h2 : eval₂ (algebraMap R K) r (reflect p.natDegree p) * r⁻¹ ^ p.natDegree = r := by
    rw [hrefl, ← aeval_def, hp']
  have hReflectEval : eval₂ (algebraMap R K) r (reflect p.natDegree p) = r ^ (p.natDegree + 1) := by
    calc eval₂ (algebraMap R K) r (reflect p.natDegree p)
        = eval₂ (algebraMap R K) r (reflect p.natDegree p) * r⁻¹ ^ p.natDegree *
            r ^ p.natDegree := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hr, one_pow, mul_one]
      _ = r ^ (p.natDegree + 1) := by rw [h2, pow_succ']
  rw [eval₂_sub, eval₂_X_pow, hReflectEval, sub_self]

theorem nonintegral_inverse_nonunit : nonIntegralInverseNonunit := by
  intro R K _ _ _ r hr hni hu
  apply hni
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  have hbInv : (b : K) * r⁻¹ = 1 := congrArg Subtype.val hb
  have hbEq : (b : K) = r := by
    calc (b : K) = (b : K) * r⁻¹ * r := by rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
      _ = r := by rw [hbInv, one_mul]
  have hmem := b.2
  rw [hbEq] at hmem
  exact isIntegral_of_mem_adjoin_inv hr hmem

end ArithmeticCore.AbelianHeights2
