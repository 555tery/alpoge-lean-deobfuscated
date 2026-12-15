/- Reading edition
Tracks weighted degrees through the twisted derivation, its iterated expressions, and
projection to construct a relation with prescribed homogeneous degrees.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.D.DerivationProjectionIdealProperties
import P.Arithmetic.W.WeightedHomogeneityOfWittProjection
import P.Arithmetic.W.WittIdealWeightedRepresentation
import P.Arithmetic.W.WeightedHomogeneousIdealMembership

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open MvPolynomial D

namespace weightedHomogeneousRelationStatement
variable {K : Type} [Field K]

theorem twistedDeriv_isWeightedHomogeneous {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {u : hInitialBound3 K} {n : ℤ}
    (hu : u.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) n) :
    (twistedDerivation p K u).IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) (n - ω 1) := by
  have e0 : ((level2 ω p ((1 : Fin 3), (0 : Fin 2)) : ℕ) : ℤ) = ω 1 := by simp [level2]
  have e1 : ((level2 ω p ((1 : Fin 3), (1 : Fin 2)) : ℕ) : ℤ) = p * ω 1 := by simp [level2]
  have h0 := pderiv_is_weighted_homogeneous hu ((1 : Fin 3), (0 : Fin 2))
  have h1 := pderiv_is_weighted_homogeneous hu ((1 : Fin 3), (1 : Fin 2))
  have hX := MvPolynomial.isWeightedHomogeneous_X K (fun v => (level2 ω p v : ℤ)) ((1 : Fin 3), (0 : Fin 2))
  have h2 := (hX.pow (p - 1)).mul h1
  rw [e0] at h0 h2
  rw [e1] at h2
  rw [wittDeriv_apply]
  refine weighted_homogeneous_add h0 ?_
  convert h2 using 1
  rw [nsmul_eq_mul, Nat.cast_sub hp]
  ring

theorem iterate_isWeightedHomogeneous {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g u : hInitialBound3 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) eg)
    (hu : u.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) e) (j : ℕ) :
    (blockProjectionMatrix (twistedDerivation p K) g u (j + 1)).IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ))
      (e + (j : ℤ) * eg - ((j : ℤ) + 1) * (ω 1 : ℤ)) := by
  induction j with
  | zero =>
    have h := twistedDeriv_isWeightedHomogeneous (K := K) hp ω hu
    show (twistedDerivation p K u).IsWeightedHomogeneous _ _
    convert h using 1
    push_cast
    ring
  | succ j ih =>
    have hng := twistedDeriv_isWeightedHomogeneous hp ω hg
    have h1 := hg.mul (twistedDeriv_isWeightedHomogeneous hp ω ih)
    have h2 := (MvPolynomial.isWeightedHomogeneous_C (fun v => (level2 ω p v : ℤ)) ((2 * j + 1 : ℕ) : K)).mul (hng.mul ih)
    rw [map_natCast] at h2
    show (g * twistedDerivation p K (blockProjectionMatrix (twistedDerivation p K) g u (j + 1)) -
      ((2 * j + 1 : ℕ) : hInitialBound3 K) * (twistedDerivation p K g * blockProjectionMatrix (twistedDerivation p K) g u
          (j + 1))).IsWeightedHomogeneous _ _
    refine weighted_homogeneous_add ?_ ?_
    · convert h1 using 1
      push_cast
      ring
    · convert h2 using 1
      push_cast
      ring

theorem proj_isWeightedHomogeneous {p : ℕ} (hp : 1 ≤ p) (ω : Fin 3 → ℕ) {g w0 u : hInitialBound3 K} {eg e : ℤ}
    (hg : g.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) eg)
    (hw : w0.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) (eg + ω 1))
    (hu : u.IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) e) :
    (proj p (twistedDerivation p K) g w0 u).IsWeightedHomogeneous (fun v => (level2 ω p v : ℤ)) (e + 2 * p * eg) := by
  unfold proj
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · convert (hg.pow (2 * p)).mul hu using 1
    rw [nsmul_eq_mul]
    push_cast
    ring
  · refine weighted_homogeneous_sum _ _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h := ((((is_weighted_homogeneous_neg hw).pow (k + 1)).mul
      (MvPolynomial.isWeightedHomogeneous_C (fun v => (level2 ω p v : ℤ)) (((k + 1).factorial : K)⁻¹))).mul
      (hg.pow (2 * p + 1 - 2 * (k + 1)))).mul (iterate_isWeightedHomogeneous hp ω hg hu k)
    rw [MvPolynomial.algebraMap_eq]
    convert h using 1
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by omega : 2 * (k + 1) ≤ 2 * p + 1)]
    push_cast
    ring

end weightedHomogeneousRelationStatement

theorem weighted_homogeneous_relation : weightedHomogeneousRelationStatement := by
  intro p _ K _ _ ω eg D κ δ T e w0 hWidthBound Q leftKer hω hg hw1 hMain hw0 hLocalSpec hQ hΔ hmem hle
  obtain ⟨hLin2, hAdd2, hdiff, hIdealEq⟩ := iteratedDerivPow p K (hInitialBound3 K) (twistedDerivation p K)
      (twistedDerivation p K w0) w0 hWidthBound hg rfl hw1
  have hX : ∀ k : ℕ, twistedDerivation p K (X ((2 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    rw [Derivation.leibniz_pow, wittDeriv_X_zero_of_ne_one p K 2 (by decide), smul_zero, smul_zero]
  have hGeneratedAux : (proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (Q ^ T)).IsWeightedHomogeneous
      (level2 ω p) (T * D + 2 * p * eg) := by
    have hDepAux := (isWeightedHomogeneous_coe_int_iff (level2 ω p) _ _).2 hMain
    have hWidthCast := (isWeightedHomogeneous_coe_int_iff (level2 ω p) _ _).2 hw0
    rw [Nat.cast_add] at hWidthCast
    have hQMem2 := (isWeightedHomogeneous_coe_int_iff (level2 ω p) _ _).2 (isWeightedHomogeneous_pow hQ T)
    have h := weightedHomogeneousRelationStatement.proj_isWeightedHomogeneous (Fact.out : p.Prime).one_lt.le ω hDepAux hWidthCast hQMem2
    refine (isWeightedHomogeneous_coe_int_iff (level2 ω p) _ _).1 ?_
    convert h using 1
    push_cast
    ring
  have hVanishImplies : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ w0 = 0 →
      eval ξ (proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (Q ^ T)) =
        eval ξ (twistedDerivation p K w0) ^ (2 * p) * eval ξ Q ^ T := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 (hdiff (Q ^ T))
    have h := congrArg (eval ξ) hr
    rw [map_mul, hξ, mul_zero, map_sub, map_mul, map_pow, map_pow] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, hMemEq⟩ := Ideal.mem_span_insert.1 hmem
  have hPowSubMem : (leftKer ^ p * Q) ^ T -
      (α * X ((2 : Fin 3), (0 : Fin 2)) ^ (D + κ)) ^ T ∈ Ideal.span {w0, hWidthBound} := by
    rw [← Ideal.Quotient.eq, hMemEq]
    simp only [map_pow, map_add, (Ideal.Quotient.eq_zero_iff_mem).2 hz, add_zero]
  obtain ⟨E, E', hEEPrimeIndep⟩ := Ideal.mem_span_pair.1 hPowSubMem
  have hc : twistedDerivation p K (leftKer ^ (p * T)) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero (hInitialBound3 K) p, zero_mul, zero_mul]
  have hAux : leftKer ^ (p * T) * proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (Q ^ T) =
      X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (α ^ T) +
        (proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (w0 * E) + proj p (twistedDerivation p K)
            (twistedDerivation p K w0) w0 (hWidthBound * E')) := by
    rw [← hLin2 _ _ hc]
    have e' : leftKer ^ (p * T) * Q ^ T =
        X ((2 : Fin 3), (0 : Fin 2)) ^ ((D + κ) * T) * α ^ T + (w0 * E + hWidthBound * E') := by
      rw [pow_mul, ← mul_pow, pow_mul]
      linear_combination -hEEPrimeIndep
    rw [e', hAdd2, hAdd2, hLin2 _ _ (hX _)]
  rw [mul_comm] at hle
  have hMemIdeal : leftKer ^ (p * T) * proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (Q ^ T) ∈
      Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w0 ^ p, hWidthBound]) := by
    have hsub : Ideal.span {w0 ^ p, hWidthBound} ≤
        Ideal.span (Set.range ![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w0 ^ p, hWidthBound]) := by
      refine Ideal.span_le.2 ?_
      rintro x (rfl | rfl)
      · exact Ideal.subset_span ⟨1, rfl⟩
      · exact Ideal.subset_span ⟨2, rfl⟩
    rw [hAux]
    refine Ideal.add_mem _ ?_ (Ideal.add_mem _ (hsub (hIdealEq E).1) (hsub (hIdealEq E').2))
    rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have hInvGen : ∀ i, (![X ((2 : Fin 3), (0 : Fin 2)) ^ e, w0 ^ p, hWidthBound] i).IsWeightedHomogeneous (level2 ω p)
      (![e, p * (eg + ω 1), p * (eg + ω 1)] i) := by
    intro i
    fin_cases i
    · have h := isWeightedHomogeneous_pow (isWeightedHomogeneous_X K (level2 ω p) ((2 : Fin 3), (0 : Fin 2)))
        e
      simpa [level2, hω] using h
    · exact isWeightedHomogeneous_pow hw0 p
    · exact hLocalSpec
  have hPe := (isWeightedHomogeneous_pow hΔ (p * T)).mul hGeneratedAux
  obtain ⟨c, hc, hWeightLeFour⟩ := weighted_homogeneous_ideal_mem_holds K (level2 ω p) _ _ _ _ hInvGen hPe hMemIdeal
  refine ⟨proj p (twistedDerivation p K) (twistedDerivation p K w0) w0 (Q ^ T), c 0, c 1, c 2, hGeneratedAux,
      hVanishImplies, ?_, (hWeightLeFour 0).1, (hWeightLeFour 1).1,
    (hWeightLeFour 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ArithmeticCore.EffectiveDiophantineBounds
