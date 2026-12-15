/- Reading edition
Defines coefficientwise differentiation on polynomials over power series, proves its
Leibniz rules, and uses a squared-root product with a degree-bounded remainder to build a
rational function satisfying a derivation identity.
-/

module

public import P.Consequences.V.VeluIsogenyDifferentialIdentities
public import P.Consequences.R.RationalFunctionDerivativeRules

@[expose] public section

namespace ArithmeticResults

open scoped PowerSeries Polynomial

variable {K : Type} [Field K]

private noncomputable def coeffDerivative3 (K : Type) [Field K] (P : K⟦X⟧[X]) : K⟦X⟧[X] :=
  PolynomialModule.equivPolynomialSelf ((PowerSeries.derivative (R := K)).mapCoeffs P)

private theorem coeff_coeff_derivation2 (P : K⟦X⟧[X]) (n : ℕ) :
    (coeffDerivative3 K P).coeff n = PowerSeries.derivative (R := K) (P.coeff n) :=
  rfl

private theorem coeff_derivation_add (P Q : K⟦X⟧[X]) :
    coeffDerivative3 K (P + Q) = coeffDerivative3 K P + coeffDerivative3 K Q := by
  ext n
  simp only [Polynomial.coeff_add, coeff_coeff_derivation2, map_add]

private theorem coeff_derivation_sub (P Q : K⟦X⟧[X]) :
    coeffDerivative3 K (P - Q) = coeffDerivative3 K P - coeffDerivative3 K Q := by
  ext n
  simp only [Polynomial.coeff_sub, coeff_coeff_derivation2, map_sub]

private theorem coeff_derivation_mul (P Q : K⟦X⟧[X]) :
    coeffDerivative3 K (P * Q) = P * coeffDerivative3 K Q + Q * coeffDerivative3 K P := by
  simp only [coeffDerivative3, Derivation.leibniz, map_add, LinearEquiv.map_smul, smul_eq_mul]

private theorem coeff_derivation_C (a : K⟦X⟧) :
    coeffDerivative3 K (Polynomial.C a) = Polynomial.C (PowerSeries.derivative (R := K) a) := by
  ext n
  rw [coeff_coeff_derivation2, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem coeff_derivation_X : coeffDerivative3 K (Polynomial.X : K⟦X⟧[X]) = 0 := by
  ext n
  rw [coeff_coeff_derivation2, Polynomial.coeff_X]
  split_ifs <;> simp

private theorem coeff_derivation_derivative_comm (P : K⟦X⟧[X]) :
    coeffDerivative3 K (Polynomial.derivative P) =
      Polynomial.derivative (coeffDerivative3 K P) := by
  ext n
  rw [coeff_coeff_derivation2, Polynomial.coeff_derivative, Polynomial.coeff_derivative,
    coeff_coeff_derivation2]
  have h : ((n : K⟦X⟧) + 1) = ((n + 1 : ℕ) : K⟦X⟧) := by push_cast; ring
  rw [h, Derivation.leibniz, Derivation.map_natCast, smul_zero, zero_add, smul_eq_mul, mul_comm]

private noncomputable def toRatFuncLaurent (K : Type) [Field K] :
    K⟦X⟧[X] →+* RatFunc (LaurentSeries K) :=
  (algebraMap (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.mapRingHom (HahnSeries.ofPowerSeries ℤ K))

private theorem toRatFuncLaurent_injective : Function.Injective (toRatFuncLaurent K) :=
  (IsFractionRing.injective (LaurentSeries K)[X] (RatFunc (LaurentSeries K))).comp
    (Polynomial.map_injective _ HahnSeries.ofPowerSeries_injective)

private theorem toRatFunc_ne_zero {P : K⟦X⟧[X]} (hP : P ≠ 0) : toRatFuncLaurent K P ≠ 0 := by
  rw [Ne, ← map_zero (toRatFuncLaurent K)]
  exact fun h => hP (toRatFuncLaurent_injective h)

private theorem toRatFunc_X : toRatFuncLaurent K Polynomial.X = RatFunc.X := by
  simp [toRatFuncLaurent, RatFunc.algebraMap_X]

private theorem toRatFunc_C (a : K⟦X⟧) :
    toRatFuncLaurent K (Polynomial.C a) = RatFunc.C (HahnSeries.ofPowerSeries ℤ K a) := by
  simp [toRatFuncLaurent, RatFunc.algebraMap_C]

private theorem ratfunc_deriv_div (n q : K⟦X⟧[X]) (hq : q ≠ 0) :
    ratFuncDerivative3 (toRatFuncLaurent K n / toRatFuncLaurent K q) =
      toRatFuncLaurent K (Polynomial.derivative n * q - n * Polynomial.derivative q) /
        toRatFuncLaurent K q ^ 2 := by
  have hq' : q.map (HahnSeries.ofPowerSeries ℤ K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff HahnSeries.ofPowerSeries_injective).mpr hq
  have h := rat_func_derivative_poly_div (n.map (HahnSeries.ofPowerSeries ℤ K))
    (q.map (HahnSeries.ofPowerSeries ℤ K)) hq'
  simp only [Polynomial.derivative_map] at h
  simp only [toRatFuncLaurent, RingHom.comp_apply, Polynomial.coe_mapRingHom, map_sub, map_mul]
  exact h

private theorem sum_div_eq_common_denominator {F : Type} [Field F] (s : Finset ℕ) (u v : ℕ → F)
    (hWitness : ∀ k ∈ s, v k ≠ 0) :
    ∑ k ∈ s, u k / v k = (∑ k ∈ s, u k * ∏ j ∈ s.erase k, v j) / ∏ k ∈ s, v k := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hP : ∏ j ∈ s.erase k, v j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hWitness j (Finset.mem_of_mem_erase hj)
  rw [← Finset.mul_prod_erase s v hk, mul_div_mul_right _ _ hP]

private noncomputable def squaredRootProduct (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∏ k ∈ Finset.Ico 1 p, (Polynomial.X - Polynomial.C (x k)) ^ 2

private noncomputable def divisionRemainderNumerator (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) : K⟦X⟧[X] :=
  ∑ k ∈ Finset.Ico 1 p,
    (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
        Polynomial.C (2 * (x k ^ 3 + A * x k + B))) *
      ∏ j ∈ (Finset.Ico 1 p).erase k, (Polynomial.X - Polynomial.C (x j)) ^ 2

private theorem division_quotient_eq_rational_form (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    toRatFuncLaurent K (Polynomial.X * squaredRootProduct p x + divisionRemainderNumerator A B p x) /
        toRatFuncLaurent K (squaredRootProduct p x) =
      veluXMap (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
  have he : ∀ k, toRatFuncLaurent K (Polynomial.X - Polynomial.C (x k)) =
      RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) := by
    intro k
    rw [map_sub, toRatFunc_X, toRatFunc_C]
  have hNonzero : ∀ k, RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k)) ≠ 0 := by
    intro k
    rw [← he]
    exact toRatFunc_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hQ : toRatFuncLaurent K (squaredRootProduct p x) ≠ 0 := by
    rw [squaredRootProduct, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by rw [map_pow, he]; exact pow_ne_zero 2 (hNonzero k)
  unfold veluXMap
  rw [map_add, add_div, map_mul, mul_div_assoc, div_self hQ, mul_one, toRatFunc_X]
  congr 1
  have hPointwise : ∀ k ∈ Finset.Ico 1 p,
      RatFunc.C (3 * HahnSeries.ofPowerSeries ℤ K (x k) ^ 2 + HahnSeries.ofPowerSeries ℤ K A) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) +
        2 * RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k) ^ 3 +
            HahnSeries.ofPowerSeries ℤ K A * HahnSeries.ofPowerSeries ℤ K (x k) +
              HahnSeries.ofPowerSeries ℤ K B) /
          (RatFunc.X - RatFunc.C (HahnSeries.ofPowerSeries ℤ K (x k))) ^ 2 =
      toRatFuncLaurent K (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
          Polynomial.C (2 * (x k ^ 3 + A * x k + B))) /
        toRatFuncLaurent K ((Polynomial.X - Polynomial.C (x k)) ^ 2) := by
    intro k _
    have h1 := hNonzero k
    simp only [map_add, map_mul, map_pow, map_sub, toRatFunc_C, toRatFunc_X, map_ofNat] at h1 ⊢
    field_simp
  rw [Finset.sum_congr rfl hPointwise, sum_div_eq_common_denominator _ _ _ fun k _ => toRatFunc_ne_zero
    (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)), divisionRemainderNumerator, squaredRootProduct, map_sum, map_prod]
  simp only [map_mul, map_prod]

private theorem squaredRootProduct_monic (p : ℕ) (x : ℕ → K⟦X⟧) : (squaredRootProduct p x).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2

private theorem natDegree_prod_sq_linear (s : Finset ℕ) (x : ℕ → K⟦X⟧) :
    (∏ j ∈ s, (Polynomial.X - Polynomial.C (x j)) ^ 2).natDegree = 2 * s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C (x k)).pow 2]
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, Finset.sum_const,
    smul_eq_mul]
  ring

private theorem remainder_natDegree_le (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    (divisionRemainderNumerator A B p x).natDegree ≤ 2 * (Finset.Ico 1 p).card - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hc := Finset.card_erase_of_mem hk
  have hpos : 0 < (Finset.Ico 1 p).card := Finset.card_pos.mpr ⟨k, hk⟩
  have h1 : (Polynomial.C (3 * x k ^ 2 + A) * (Polynomial.X - Polynomial.C (x k)) +
      Polynomial.C (2 * (x k ^ 3 + A * x k + B))).natDegree ≤ 1 := by
    compute_degree
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [natDegree_prod_sq_linear, hc]
  omega

private theorem wronskian_ne_zero (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧) :
    Polynomial.derivative (Polynomial.X * squaredRootProduct p x + divisionRemainderNumerator A B p x) *
        squaredRootProduct p x -
      (Polynomial.X * squaredRootProduct p x + divisionRemainderNumerator A B p x) *
        Polynomial.derivative (squaredRootProduct p x) ≠ 0 := by
  have hMon : (squaredRootProduct p x).Monic := squaredRootProduct_monic p x
  have hdeg : (squaredRootProduct p x).natDegree = 2 * (Finset.Ico 1 p).card :=
    natDegree_prod_sq_linear _ x
  have htail := remainder_natDegree_le A B p x
  set Q := squaredRootProduct p x with hQ
  set M := divisionRemainderNumerator A B p x with hM
  have hW : Polynomial.derivative (Polynomial.X * Q + M) * Q -
        (Polynomial.X * Q + M) * Polynomial.derivative Q =
      Q ^ 2 + (Polynomial.derivative M * Q - M * Polynomial.derivative Q) := by
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [hW]
  intro h0
  have h1 : (Q ^ 2).coeff (2 * Q.natDegree) = 1 := by
    have h := (hMon.pow 2).coeff_natDegree
    rwa [hMon.natDegree_pow 2] at h
  have h2 : (Polynomial.derivative M * Q - M * Polynomial.derivative Q).coeff
      (2 * Q.natDegree) = 0 := by
    rcases Nat.eq_zero_or_pos (Finset.Ico 1 p).card with hs | hs
    · have hMBound : M = 0 := by
        rw [hM, divisionRemainderNumerator, Finset.card_eq_zero.mp hs, Finset.sum_empty]
      simp [hMBound]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le M
        omega
      · refine Polynomial.natDegree_mul_le.trans_lt ?_
        have := Polynomial.natDegree_derivative_le Q
        omega
  have hc := congrArg (fun P => Polynomial.coeff P (2 * Q.natDegree)) h0
  simp only [Polynomial.coeff_add, h1, h2, add_zero, Polynomial.coeff_zero] at hc
  exact one_ne_zero hc

private theorem coeff_derivation_curve_identity (A B hFamily7 JacobianTransfer : K⟦X⟧) (N Q f W M : K⟦X⟧[X])
    (hf : f = Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B)
    (hDense : W = Polynomial.derivative N * Q - N * Polynomial.derivative Q)
    (hMAux4 : M = coeffDerivative3 K N * Q - N * coeffDerivative3 K Q) (hW : W ≠ 0)
    (hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C hFamily7 * N * Q ^ 2 + Polynomial.C JacobianTransfer * Q ^ 3)) :
    Q * (Polynomial.C (PowerSeries.derivative (R := K) hFamily7) * N * Q ^ 2 +
        Polynomial.C (PowerSeries.derivative (R := K) JacobianTransfer) * Q ^ 3) =
      (Polynomial.C (PowerSeries.derivative (R := K) A) * Polynomial.X +
          Polynomial.C (PowerSeries.derivative (R := K) B)) * W ^ 2 +
        2 * f * W * Polynomial.derivative M - Polynomial.derivative f * W * M -
          2 * f * Polynomial.derivative W * M := by
  have h1 := congrArg (coeffDerivative3 K) hP
  have h2 := congrArg Polynomial.derivative hP
  subst hf hDense hMAux4
  apply mul_left_cancel₀ hW
  simp only [pow_two, pow_three, coeff_derivation_add, coeff_derivation_sub, coeff_derivation_mul,
    coeff_derivation_C, coeff_derivation_X, coeff_derivation_derivative_comm, Polynomial.derivative_add,
    Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
    Polynomial.derivative_C] at h1 h2 ⊢
  linear_combination
    (-(Polynomial.derivative N * Q - N * Polynomial.derivative Q)) * h1 +
      4 * (Polynomial.derivative N * coeffDerivative3 K Q -
        coeffDerivative3 K N * Polynomial.derivative Q) * hP +
      (coeffDerivative3 K N * Q - N * coeffDerivative3 K Q) * h2

theorem quotient_curve_derivation_witness : VeluParameterDerivativeReduction := by
  intro K _ _ A B p x H
  have hI := division_quotient_eq_rational_form A B p x
  have hQNonneg : squaredRootProduct p x ≠ 0 := (squaredRootProduct_monic p x).ne_zero
  have hWNeZero := wronskian_ne_zero A B p x
  have hAFour : HahnSeries.ofPowerSeries ℤ K (veluCoeffA A p x) =
      veluCoeffA (HahnSeries.ofPowerSeries ℤ K A) p (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [veluCoeffA, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  have hPoly : HahnSeries.ofPowerSeries ℤ K (veluCoeffB A B p x) =
      veluCoeffB (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) := by
    simp only [veluCoeffB, map_sub, map_mul, map_sum, map_add, map_pow, map_ofNat]
  set Q := squaredRootProduct p x
  set N := Polynomial.X * Q + divisionRemainderNumerator A B p x
  set W := Polynomial.derivative N * Q - N * Polynomial.derivative Q with hDense
  set f : K⟦X⟧[X] := Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B with hf
  set M := coeffDerivative3 K N * Q - N * coeffDerivative3 K Q with hMAux4
  set hFamily7 := veluCoeffA A p x
  set JacobianTransfer := veluCoeffB A B p x
  have hfNeZero : f ≠ 0 := by
    intro h
    have h3 : f.coeff 3 = 1 := by
      rw [hf]
      simp
    rw [h, Polynomial.coeff_zero] at h3
    exact zero_ne_one h3
  have hApply3 : toRatFuncLaurent K f =
      weierstrassCubic2 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) := by
    simp [hf, weierstrassCubic2, toRatFunc_X, toRatFunc_C]
  have hDerivative : ratFuncDerivative3 (toRatFuncLaurent K N / toRatFuncLaurent K Q) =
      toRatFuncLaurent K W / toRatFuncLaurent K Q ^ 2 := ratfunc_deriv_div N Q hQNonneg
  have hq := toRatFunc_ne_zero hQNonneg
  have hw := toRatFunc_ne_zero hWNeZero
  have hfq := toRatFunc_ne_zero hfNeZero
  unfold VeluDifferentialIdentity at H
  rw [← hI, ← hAFour, ← hPoly, ← hApply3, hDerivative, ← toRatFunc_C, ← toRatFunc_C] at H
  have hP : f * W ^ 2 = Q * (N ^ 3 + Polynomial.C hFamily7 * N * Q ^ 2 + Polynomial.C JacobianTransfer * Q ^ 3) := by
    apply toRatFuncLaurent_injective
    field_simp at H
    simp only [map_mul, map_add, map_pow]
    linear_combination H
  have hT := congrArg (toRatFuncLaurent K) (coeff_derivation_curve_identity A B hFamily7 JacobianTransfer N Q f W M hf hDense hMAux4 hWNeZero hP)
  refine ⟨toRatFuncLaurent K M / toRatFuncLaurent K (f * W), ?_⟩
  have hPi := congrArg (toRatFuncLaurent K) hP
  have hd : Polynomial.derivative f = 3 * Polynomial.X ^ 2 + Polynomial.C A := by
    rw [hf, Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    simp only [Nat.cast_ofNat, Nat.reduceSub, map_ofNat]
  have hf' : toRatFuncLaurent K (Polynomial.derivative f) =
      3 * RatFunc.X ^ 2 + RatFunc.C (HahnSeries.ofPowerSeries ℤ K A) := by
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_ofNat, toRatFunc_X, toRatFunc_C]
  have h2 : (2 : RatFunc (LaurentSeries K)) ≠ 0 := by
    have h2' : (2 : K⟦X⟧[X]) ≠ 0 := by
      intro h
      have h0 : ((2 : ℕ) : K⟦X⟧[X]) = 0 := by exact_mod_cast h
      have h' := congrArg (fun P : K⟦X⟧[X] => PowerSeries.constantCoeff (R := K) (P.coeff 0)) h0
      simp only [Polynomial.natCast_coeff_zero, map_natCast, Polynomial.coeff_zero, map_zero] at h'
      exact two_ne_zero (by exact_mod_cast h' : (2 : K) = 0)
    rw [← map_ofNat (toRatFuncLaurent K) 2]
    exact toRatFunc_ne_zero h2'
  rw [← hI]
  unfold weierstrassDifferentialOperator
  rw [← hApply3, ratfunc_deriv_div M (f * W) (mul_ne_zero hfNeZero hWNeZero), ← hf']
  simp only [← toRatFunc_C, ← toRatFunc_X]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at hT
  simp only [map_mul, map_add, map_pow] at hPi
  simp only [Polynomial.derivative_mul, map_mul, map_add, map_sub]
  have hg : (toRatFuncLaurent K N / toRatFuncLaurent K Q) ^ 3 +
      toRatFuncLaurent K (Polynomial.C hFamily7) * (toRatFuncLaurent K N / toRatFuncLaurent K Q) +
        toRatFuncLaurent K (Polynomial.C JacobianTransfer) =
      toRatFuncLaurent K f * toRatFuncLaurent K W ^ 2 / toRatFuncLaurent K Q ^ 4 := by
    rw [eq_div_iff (pow_ne_zero 4 hq)]
    field_simp
    linear_combination (-1 : RatFunc (LaurentSeries K)) * hPi
  rw [hg]
  field_simp
  linear_combination hT

end ArithmeticResults
