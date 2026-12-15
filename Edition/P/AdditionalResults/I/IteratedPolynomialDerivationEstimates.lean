/- Reading edition
Expands the five-variable derivation into partial derivatives, bounds its degree increase
and coefficient norm, and iterates these estimates on the coordinate variables.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.I.IteratedDerivationGrowthSpecification
import P.AdditionalResults.P.PolynomialCoefficientNormAndDegreeBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G

namespace PolynomialDerivationEstimates

open MvPolynomial

abbrev hFirstProduct2 : Type := MvPolynomial (Fin 5) ℤ

theorem D_eq_pderiv (f : hFirstProduct2) : CyclicIsogenyBounds.D ℤ f = pderiv 0 f - (2 * CyclicIsogenyBounds.aVar ℤ ^ 2 * (2 * CyclicIsogenyBounds.lambdaVar ℤ - 1)) * pderiv 1 f +
    CyclicIsogenyBounds.aVar ℤ * ((CyclicIsogenyBounds.pVar ℤ ^ 2 - CyclicIsogenyBounds.qVar ℤ) * pderiv 2 f + (4 * (CyclicIsogenyBounds.pVar ℤ * CyclicIsogenyBounds.qVar ℤ - CyclicIsogenyBounds.rVar ℤ)) * pderiv 3 f +
      (6 * (CyclicIsogenyBounds.pVar ℤ * CyclicIsogenyBounds.rVar ℤ - CyclicIsogenyBounds.qVar ℤ ^ 2)) * pderiv 4 f) + CyclicIsogenyBounds.aLambdaTimesLambdaSubOne ℤ * pderiv 2 f := by
  simp only [CyclicIsogenyBounds.D, CyclicIsogenyBounds.e, CyclicIsogenyBounds.pCoordinateDerivation, Derivation.add_apply, Derivation.sub_apply, Derivation.smul_apply,
    smul_eq_mul]

theorem total_degree_add_le_of_le2 {a b : hFirstProduct2} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a + b).totalDegree ≤ n :=
  (totalDegree_add a b).trans (max_le ha hb)

theorem total_degree_sub_le_of_le2 {a b : hFirstProduct2} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a - b).totalDegree ≤ n :=
  (totalDegree_sub a b).trans (max_le ha hb)

theorem total_degree_mul_le_of_le {a b : hFirstProduct2} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem total_degree_pow_le_of_le {a : hFirstProduct2} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem total_degree_var_le_one (i : Fin 5) : (X i : hFirstProduct2).totalDegree ≤ 1 := by
  rw [totalDegree_X]

theorem total_degree_of_nat_le_zero2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : hFirstProduct2).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem total_degree_one_le_zero : (1 : hFirstProduct2).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem total_degree_pderiv_le_sub_one2 (i : Fin 5) (f : hFirstProduct2) : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases hmi : m i = 0
  · rw [hmi, Nat.cast_zero, mul_zero, monomial_zero, totalDegree_zero]
    exact Nat.zero_le _
  · refine (totalDegree_monomial_le _ _).trans ?_
    have hle : Finsupp.single i 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      omega
    have hsplit : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
    have hsum : (m.sum fun _ e => e) = ((m - Finsupp.single i 1).sum fun _ e => e) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have := le_totalDegree hm
    have hb : ((m - Finsupp.single i 1).sum fun _ => id) = ((m - Finsupp.single i 1).sum fun _ e => e) := rfl
    omega

theorem total_degree_derivation_le_add_two (f : hFirstProduct2) : (CyclicIsogenyBounds.D ℤ f).totalDegree ≤ f.totalDegree + 2 := by
  rcases Nat.eq_zero_or_pos f.totalDegree with h0 | hpos
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap,
      totalDegree_zero]
    exact Nat.zero_le _
  · have hp : ∀ k : Fin 5, (pderiv k f).totalDegree ≤ f.totalDegree - 1 := fun k => total_degree_pderiv_le_sub_one2 k f
    have key : (CyclicIsogenyBounds.D ℤ f).totalDegree ≤ 3 + (f.totalDegree - 1) := by
      rw [D_eq_pderiv]
      refine total_degree_add_le_of_le2 (total_degree_add_le_of_le2 (total_degree_sub_le_of_le2 ?_ ?_) ?_) ?_
      · exact (hp 0).trans (by omega)
      · refine (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_of_nat_le_zero2 2) (total_degree_pow_le_of_le 2 (total_degree_var_le_one 1)))
          (total_degree_sub_le_of_le2 (total_degree_mul_le_of_le (total_degree_of_nat_le_zero2 2) (total_degree_var_le_one 0)) (total_degree_one_le_zero.trans (Nat.zero_le 1)))) (hp 1)).trans ?_
        omega
      · refine (total_degree_mul_le_of_le (total_degree_var_le_one 1) (total_degree_add_le_of_le2 (n := 2 + (f.totalDegree - 1)) (total_degree_add_le_of_le2 ?_ ?_) ?_)).trans
          (Nat.le_of_eq (by omega))
        · exact (total_degree_mul_le_of_le (total_degree_sub_le_of_le2 (total_degree_pow_le_of_le 2 (total_degree_var_le_one 2)) ((total_degree_var_le_one 3).trans (by omega))) (hp 2)).trans
            (by omega)
        · exact (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_of_nat_le_zero2 4)
            (total_degree_sub_le_of_le2 (total_degree_mul_le_of_le (total_degree_var_le_one 2) (total_degree_var_le_one 3)) ((total_degree_var_le_one 4).trans (by omega)))) (hp 3)).trans
            (by omega)
        · exact (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_of_nat_le_zero2 6)
            (total_degree_sub_le_of_le2 (total_degree_mul_le_of_le (total_degree_var_le_one 2) (total_degree_var_le_one 4)) (total_degree_pow_le_of_le 2 (total_degree_var_le_one 3)))) (hp 4)).trans (by omega)
      · exact (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_mul_le_of_le (total_degree_var_le_one 1) (total_degree_var_le_one 0)) (total_degree_sub_le_of_le2 (total_degree_var_le_one 0)
          (total_degree_one_le_zero.trans (Nat.zero_le 1)))) (hp 2)).trans (by omega)
    omega

theorem coeff_norm_var (i : Fin 5) : mvPolynomialCoeffNorm (X i : hFirstProduct2) = 1 := by
  rw [X, Bounds20.coeff_norm_monomial4]
  rfl

theorem coeff_norm_neg6 (f : hFirstProduct2) : mvPolynomialCoeffNorm (-f) = mvPolynomialCoeffNorm f := by
  unfold mvPolynomialCoeffNorm
  rw [support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_neg, Int.natAbs_neg]

theorem coeff_norm_sub_le2 (f g : hFirstProduct2) : mvPolynomialCoeffNorm (f - g) ≤ mvPolynomialCoeffNorm f + mvPolynomialCoeffNorm g := by
  rw [sub_eq_add_neg, ← coeff_norm_neg6 g]
  exact Bounds20.coeffNorm_add_le9 _ _

theorem coeff_norm_of_nat (n : ℕ) [n.AtLeastTwo] : mvPolynomialCoeffNorm (OfNat.ofNat n : hFirstProduct2) = n := by
  rw [← map_ofNat C n, Bounds20.coeff_norm_const]
  rfl

theorem coeff_norm_mul_le_of_le2 {a b : hFirstProduct2} {p q : ℕ} (ha : mvPolynomialCoeffNorm a ≤ p) (hb : mvPolynomialCoeffNorm b ≤ q) :
    mvPolynomialCoeffNorm (a * b) ≤ p * q :=
  (Bounds20.coeff_norm_mul_le4 a b).trans (Nat.mul_le_mul ha hb)

theorem coeff_norm_add_le_of_le2 {a b : hFirstProduct2} {p q : ℕ} (ha : mvPolynomialCoeffNorm a ≤ p) (hb : mvPolynomialCoeffNorm b ≤ q) :
    mvPolynomialCoeffNorm (a + b) ≤ p + q :=
  (Bounds20.coeffNorm_add_le9 a b).trans (Nat.add_le_add ha hb)

theorem coeff_norm_sub_le_of_le2 {a b : hFirstProduct2} {p q : ℕ} (ha : mvPolynomialCoeffNorm a ≤ p) (hb : mvPolynomialCoeffNorm b ≤ q) :
    mvPolynomialCoeffNorm (a - b) ≤ p + q :=
  (coeff_norm_sub_le2 a b).trans (Nat.add_le_add ha hb)

theorem coeff_norm_pow_le_of_le2 {a : hFirstProduct2} {p : ℕ} (n : ℕ) (ha : mvPolynomialCoeffNorm a ≤ p) : mvPolynomialCoeffNorm (a ^ n) ≤ p ^ n :=
  (Bounds20.coeff_norm_pow_le3 a n).trans (Nat.pow_le_pow_left ha n)

theorem coeff_norm_var_le_one (i : Fin 5) : mvPolynomialCoeffNorm (X i : hFirstProduct2) ≤ 1 := (coeff_norm_var i).le

theorem coeff_norm_of_nat_le (n : ℕ) [n.AtLeastTwo] : mvPolynomialCoeffNorm (OfNat.ofNat n : hFirstProduct2) ≤ n := (coeff_norm_of_nat n).le

theorem coeff_norm_derivation_le (f : hFirstProduct2) : mvPolynomialCoeffNorm (CyclicIsogenyBounds.D ℤ f) ≤ 31 * (f.totalDegree * mvPolynomialCoeffNorm f) := by
  have hp : ∀ k : Fin 5, mvPolynomialCoeffNorm (pderiv k f) ≤ f.totalDegree * mvPolynomialCoeffNorm f :=
    fun k => (polynomial_partial_derivative_bounds (Fin 5) k f).1
  rw [D_eq_pderiv]
  have c1 : mvPolynomialCoeffNorm (2 * CyclicIsogenyBounds.aVar ℤ ^ 2 * (2 * CyclicIsogenyBounds.lambdaVar ℤ - 1) : hFirstProduct2) ≤ 2 * 1 ^ 2 * (2 * 1 + 1) :=
    coeff_norm_mul_le_of_le2 (coeff_norm_mul_le_of_le2 (coeff_norm_of_nat_le 2) (coeff_norm_pow_le_of_le2 2 (coeff_norm_var_le_one 1)))
      (coeff_norm_sub_le_of_le2 (coeff_norm_mul_le_of_le2 (coeff_norm_of_nat_le 2) (coeff_norm_var_le_one 0)) Bounds20.coeff_norm_one_le2)
  have c2 : mvPolynomialCoeffNorm (CyclicIsogenyBounds.pVar ℤ ^ 2 - CyclicIsogenyBounds.qVar ℤ : hFirstProduct2) ≤ 1 ^ 2 + 1 :=
    coeff_norm_sub_le_of_le2 (coeff_norm_pow_le_of_le2 2 (coeff_norm_var_le_one 2)) (coeff_norm_var_le_one 3)
  have hCoeffA : mvPolynomialCoeffNorm (4 * (CyclicIsogenyBounds.pVar ℤ * CyclicIsogenyBounds.qVar ℤ - CyclicIsogenyBounds.rVar ℤ) : hFirstProduct2) ≤ 4 * (1 * 1 + 1) :=
    coeff_norm_mul_le_of_le2 (coeff_norm_of_nat_le 4) (coeff_norm_sub_le_of_le2 (coeff_norm_mul_le_of_le2 (coeff_norm_var_le_one 2) (coeff_norm_var_le_one 3)) (coeff_norm_var_le_one 4))
  have hCoeffB : mvPolynomialCoeffNorm (6 * (CyclicIsogenyBounds.pVar ℤ * CyclicIsogenyBounds.rVar ℤ - CyclicIsogenyBounds.qVar ℤ ^ 2) : hFirstProduct2) ≤ 6 * (1 * 1 + 1 ^ 2) :=
    coeff_norm_mul_le_of_le2 (coeff_norm_of_nat_le 6) (coeff_norm_sub_le_of_le2 (coeff_norm_mul_le_of_le2 (coeff_norm_var_le_one 2) (coeff_norm_var_le_one 4)) (coeff_norm_pow_le_of_le2 2 (coeff_norm_var_le_one 3)))
  have hCoeffC : mvPolynomialCoeffNorm (CyclicIsogenyBounds.aLambdaTimesLambdaSubOne ℤ : hFirstProduct2) ≤ 1 * 1 * (1 + 1) :=
    coeff_norm_mul_le_of_le2 (coeff_norm_mul_le_of_le2 (coeff_norm_var_le_one 1) (coeff_norm_var_le_one 0)) (coeff_norm_sub_le_of_le2 (coeff_norm_var_le_one 0) Bounds20.coeff_norm_one_le2)
  refine (coeff_norm_add_le_of_le2 (coeff_norm_add_le_of_le2 (coeff_norm_sub_le_of_le2 (hp 0) (coeff_norm_mul_le_of_le2 c1 (hp 1)))
    (coeff_norm_mul_le_of_le2 (coeff_norm_var_le_one 1) (coeff_norm_add_le_of_le2 (coeff_norm_add_le_of_le2 (coeff_norm_mul_le_of_le2 c2 (hp 2)) (coeff_norm_mul_le_of_le2 hCoeffA (hp 3)))
      (coeff_norm_mul_le_of_le2 hCoeffB (hp 4))))) (coeff_norm_mul_le_of_le2 hCoeffC (hp 2))).trans ?_
  apply Nat.le_of_eq
  ring

end PolynomialDerivationEstimates

open MvPolynomial PolynomialDerivationEstimates

theorem iterated_derivation_bounds : IteratedDerivationBounds := by
  intro j i
  induction j with
  | zero =>
    refine ⟨?_, ?_⟩
    · exact total_degree_var_le_one i
    · simp [coeff_norm_var]
  | succ j ih =>
    obtain ⟨hd, hn⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨(total_degree_derivation_le_add_two _).trans (by omega), (coeff_norm_derivation_le _).trans ?_⟩
    have h1 : 31 * (1 + 2 * j) ≤ 100 * (j + 1 + 1) := by omega
    have h2 : (100 * (j + 1)) ^ j ≤ (100 * (j + 1 + 1)) ^ j := Nat.pow_le_pow_left (by omega) j
    calc 31 * (((⇑(CyclicIsogenyBounds.D ℤ))^[j] (X i)).totalDegree * mvPolynomialCoeffNorm ((⇑(CyclicIsogenyBounds.D ℤ))^[j] (X i)))
        ≤ 31 * ((1 + 2 * j) * (100 * (j + 1)) ^ j) :=
          Nat.mul_le_mul_left 31 (Nat.mul_le_mul hd hn)
      _ = (31 * (1 + 2 * j)) * (100 * (j + 1)) ^ j := by ring
      _ ≤ (100 * (j + 1 + 1)) * (100 * (j + 1 + 1)) ^ j := Nat.mul_le_mul h1 h2
      _ = (100 * (j + 1 + 1)) ^ (j + 1) := by ring

end CyclicIsogenyBounds.G
