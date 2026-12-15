/- Reading edition
Shows that a complex polynomial root branch takes rational values at only finitely many
reciprocal naturals when the original polynomial has no rational polynomial root.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial
namespace RootlessSpecializationReduction

namespace MonicPolynomialRootBound

theorem map_aeval_aeval6 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (φ : A →ₐ[ℚ] B) (x y : A) (R : BivariateRatPolynomial) : φ (aevalAeval x y R) = aevalAeval (φ x) (φ y) R := by
  have h : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congrArg (fun f : BivariateRatPolynomial →ₐ[ℚ] B => f R) h

theorem eval_eq_aevalAeval_X (R : BivariateRatPolynomial) (q : ℚ[X]) : R.eval q = aevalAeval X q R := by
  have h : ((aeval q : BivariateRatPolynomial →ₐ[ℚ[X]] ℚ[X]).restrictScalars ℚ) = aevalAeval X q :=
    (aevalAevalEquiv ℚ ℚ[X]).symm.injective (by simp)
  simpa [aeval_def] using congrArg (fun f : BivariateRatPolynomial →ₐ[ℚ] ℚ[X] => f R) h

theorem one_div_natCast_injective (K : Type*) [Field K] [CharZero K] :
    Function.Injective fun n : ℕ => 1 / (n : K) := by
  intro m n h
  simpa using h

end MonicPolynomialRootBound

open MonicPolynomialRootBound in
theorem aeval_eval_eq_zero (R : BivariateRatPolynomial) (η : PowerSeries ℂ) (h : aevalAeval PowerSeries.X η R = 0) (p : ℂ[X])
    (hp : (p : PowerSeries ℂ) = η) (s : ℂ) : aevalAeval s (p.eval s) R = 0 := by
  let c : ℂ[X] →ₐ[ℚ] PowerSeries ℂ := (coeToPowerSeries.algHom ℂ).restrictScalars ℚ
  have hc : ∀ f : ℂ[X], c f = (f : PowerSeries ℂ) := fun f => by simp [c]
  have hF : aevalAeval (X : ℂ[X]) p R = 0 := by
    apply coe_injective ℂ
    rw [← hc, map_aeval_aeval6, hc, hc, coe_X, hp, h]
    simp
  have := map_aeval_aeval6 ((aeval s : ℂ[X] →ₐ[ℂ] ℂ).restrictScalars ℚ) X p R
  rw [hF] at this
  simpa [aeval_def] using this.symm

open MonicPolynomialRootBound in
theorem finite_rational_reciprocal_values (R : BivariateRatPolynomial) (hq : ∀ q : ℚ[X], R.eval q ≠ 0) (p : ℂ[X])
    (hRoot5 : ∀ s : ℂ, aevalAeval s (p.eval s) R = 0) :
    {n : ℕ | ∃ r : ℚ, p.eval (1 / (n : ℂ)) = r}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  choose! r hr using fun n (hn : n ∈ t) => ht hn
  let v : ℕ → ℚ := fun n => 1 / (n : ℚ)
  have hWitness : Set.InjOn v t := (one_div_natCast_injective ℚ).injOn
  set q : ℚ[X] := Lagrange.interpolate t v r
  have hqp : q.map (algebraMap ℚ ℂ) = p := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq t
      (v := fun n : ℕ => 1 / (n : ℂ)) (one_div_natCast_injective ℂ).injOn ?_ ?_ ?_
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r hWitness)
    · rw [hcard]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · intro n hn
      have h1 : (1 / (n : ℂ)) = algebraMap ℚ ℂ (v n) := by simp [v]
      rw [h1, eval_map, eval₂_at_apply, Lagrange.eval_interpolate_at_node r hWitness hn, ← h1, hr n hn]
      simp
  apply hq q
  apply map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [Polynomial.map_zero]
  refine Polynomial.funext fun s => ?_
  rw [eval_zero, eval_map_algebraMap, eval_eq_aevalAeval_X]
  have := map_aeval_aeval6 ((aeval s : ℚ[X] →ₐ[ℚ] ℂ)) X q R
  simp only [aeval_X] at this
  rw [this, ← eval_map_algebraMap, hqp, hRoot5]

end RootlessSpecializationReduction
end ArithmeticCore.Deduction2.RationalValues2
