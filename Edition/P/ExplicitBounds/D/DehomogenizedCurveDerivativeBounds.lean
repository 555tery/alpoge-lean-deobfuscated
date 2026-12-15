/- Reading edition
Combines dehomogenization identities, weighted degree estimates and a characteristic
polynomial construction to obtain auxiliary polynomial data for a curve reduced from Witt
coefficients.
-/

import P.ExplicitBounds.B.BinaryHomogenizationAndIrreducibility
import P.ExplicitBounds.W.WeightedHomogeneityOfCompanionNorms
import P.ExplicitBounds.B.BivariateWeightedDegreeArithmetic
import P.ExplicitBounds.A.AdjoinRootCharpolyDegreeBounds

noncomputable section
namespace ArithBounds.Curves2
open Polynomial

variable {K : Type} [Field K]

theorem coeff_coeffwise_derivative (u : K[X][X]) (i : ℕ) : (innerDerivative u).coeff i = derivative (u.coeff i) := by
  simp only [innerDerivative, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeff_derivative_add3 (u v : K[X][X]) : innerDerivative (u + v) = innerDerivative u + innerDerivative v := by
  ext1 i; simp [coeff_coeffwise_derivative]

private theorem coeff_derivative_C (c : K[X]) : innerDerivative (C c) = C (derivative c) := by
  ext1 i; rw [coeff_coeffwise_derivative, coeff_C, coeff_C]; split_ifs <;> simp

private theorem coeff_derivative_mul_X (u : K[X][X]) : innerDerivative (u * X) = innerDerivative u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_coeffwise_derivative]

private theorem coeff_derivative_mul_C (u : K[X][X]) (c : K[X]) :
    innerDerivative (u * C c) = innerDerivative u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_coeffwise_derivative, coeff_mul_C, derivative_mul]

private theorem derivative_dehomogenize_binary (F : ArithmeticCore.D.BinaryPolynomial K) :
    derivative (dehomogenizeBinaryForm F) = dehomogenizeBinaryForm (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeBinaryForm]
  | add P Q hP hQ => simp only [dehomogenizeBinaryForm, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeBinaryForm, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem derivative_dehomogenize_ternary (P : MvPolynomial (Fin 3) K) :
    derivative (dehomogenizeTernaryForm P) = dehomogenizeTernaryForm (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeTernaryForm]
  | add P Q hP hQ => simp only [dehomogenizeTernaryForm, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeTernaryForm, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem coeff_derivative_dehomogenize_ternary (P : MvPolynomial (Fin 3) K) :
    innerDerivative (dehomogenizeTernaryForm P) = dehomogenizeTernaryForm (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogenizeTernaryForm, Polynomial.algebraMap_apply, coeff_derivative_C]
  | add P Q hP hQ => simp only [dehomogenizeTernaryForm, map_add, coeff_derivative_add3] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenizeTernaryForm, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, coeff_derivative_mul_X, hP]; ring
    · simp [MvPolynomial.pderiv_X, coeff_derivative_mul_C, hP]; ring

theorem coeff_partial_derivative (i : Fin 2) (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) (n : ℕ) :
    (ArithmeticCore.D.coefficientPartialDerivative i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [ArithmeticCore.D.coefficientPartialDerivative, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem derivative_dehomogenize (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) :
    derivative (dehomogenize G) = dehomogenize (derivative G) := by
  simp only [dehomogenize, derivative_map]

private theorem dehomogenize_partial_one (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) :
    dehomogenize (ArithmeticCore.D.coefficientPartialDerivative 1 G) = innerDerivative (dehomogenize G) := by
  ext1 n
  rw [coeff_dehomogenize2, coeff_coeffwise_derivative, coeff_dehomogenize2, coeff_partial_derivative,
    derivative_dehomogenize_binary]

private theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem weighted_euler_identity2 {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]} (hG :
    ArithmeticCore.D.WeightedMonicForm a N G) :
    C (MvPolynomial.X 0) * ArithmeticCore.D.coefficientPartialDerivative 0 G + C (MvPolynomial.X 1) *
        ArithmeticCore.D.coefficientPartialDerivative 1 G +
      C (a : ArithmeticCore.D.BinaryPolynomial K) * (X * derivative G) = C ((a * N : ℕ) : ArithmeticCore.D.BinaryPolynomial K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_partial_derivative, coeff_X_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : ArithmeticCore.D.BinaryPolynomial K) + (a : ArithmeticCore.D.BinaryPolynomial K) * n = ((a * N : ℕ) :
        ArithmeticCore.D.BinaryPolynomial K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem dehomogenized_weighted_euler {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) :
    dehomogenize (ArithmeticCore.D.coefficientPartialDerivative 0 G) + C X * innerDerivative (dehomogenize G) +
      C (a : K[X]) * (X * derivative (dehomogenize G)) =
      C ((a * N : ℕ) : K[X]) * dehomogenize G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (weighted_euler_identity2 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← dehomogenize_partial_one]
  simpa [dehomogenize] using e

private theorem map_curve_invariant {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (threeVariableEmbedding G) = threeVariableEmbedding (G.map (MvPolynomial.map f)) := by
  simp only [threeVariableEmbedding, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem dehomogenize_ternary_of_nested (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) :
    dehomogenizeTernaryForm (threeVariableEmbedding G) = dehomogenize G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [dehomogenize, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem weighted_bound_iff_coeff {a : ℕ} {n : ℤ} {u : K[X][X]} :
    HasWeightedDegreeBound a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem weighted_bound_C_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeBound a n u) (c : K[X]) :
    HasWeightedDegreeBound a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using HasWeightedDegreeBound.topPath (K := K) (a := a) _
  · exact (HasWeightedDegreeBound.const_mul_iff hc).mpr hu

private theorem weighted_bound_sum {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, HasWeightedDegreeBound a n (f i)) : HasWeightedDegreeBound a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasWeightedDegreeBound a n) (fun _ _ => HasWeightedDegreeBound.add) (HasWeightedDegreeBound.topPath n) hf

private theorem weighted_bound_pow {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeBound a n u) (k : ℕ) :
    HasWeightedDegreeBound a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using HasWeightedDegreeBound.const_X_pow_mul_X_pow (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem weighted_bound_dehomogenize {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) : HasWeightedDegreeBound a (a * N) (dehomogenize G) := by
  intro i hi
  rw [coeff_dehomogenize2] at hi ⊢
  by_cases hiLeN2 : i ≤ N
  · have h1 := nat_degree_dehomogenize_binary_le (hG.hom i hiLeN2)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiLeN2]
    have h3 : ((dehomogenizeBinaryForm (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [dehomogenizeBinaryForm])).elim

private theorem dehomogenize_ternary_eq_sum (P : MvPolynomial (Fin 3) K) :
    dehomogenizeTernaryForm P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [dehomogenizeTernaryForm, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem weighted_bound_dehomogenize_ternary {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (curveWeights a) e) : HasWeightedDegreeBound a e (dehomogenizeTernaryForm P) := by
  rw [weighted_bound_iff_coeff]
  intro i j hij
  rw [dehomogenize_ternary_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, curveWeights]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def derivativeNormCofactor (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem dvd_norm_sub_cofactor_mul_derivative (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      derivativeNormCofactor G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hAevalChiZero : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hIndexWeightEq : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, hIndexWeightEq, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at hAevalChiZero
  have hb : AdjoinRoot.mk G (derivativeNormCofactor G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [derivativeNormCofactor, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hAevalChiZero

private theorem weighted_bound_norm_multiplier {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (hIndexWeightEq : G.natDegree = N) (hN : 1 ≤ N) (hw : HasWeightedDegreeBound a (a * N) G) :
    HasWeightedDegreeBound a (a * (N - 1) * (N - 1)) (derivativeNormCofactor G hG) := by
  have hw' : HasWeightedDegreeBound a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : HasWeightedDegreeBound a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.derivative3 using 1; push_cast [Nat.cast_sub hN]; ring
  refine weighted_bound_sum _ _ fun k hk => ?_
  rw [Finset.mem_range, hIndexWeightEq] at hk
  refine HasWeightedDegreeBound.mono ?_ (weighted_bound_C_mul (weighted_bound_pow hd k) _)
  have h1 := left_mul_charpoly_coeff_degree_le hG hIndexWeightEq hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem is_homogeneous_nat_cast_add_one (n : ℕ) :
    ((n : ArithmeticCore.D.BinaryPolynomial K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem is_homogeneous_derivative_coeff {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (is_homogeneous_nat_cast_add_one (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_eq_zero_of_weight_lt2 {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]} (hG :
    ArithmeticCore.D.WeightedMonicForm a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_directional_derivative2 (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) (α β : K) (lam :
    ArithmeticCore.D.BinaryPolynomial K) (i : ℕ) :
    (ArithmeticCore.D.weightedDirectionalDerivative G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : ArithmeticCore.D.BinaryPolynomial K) + 1)) := by
  simp [ArithmeticCore.D.weightedDirectionalDerivative, coeff_partial_derivative, coeff_derivative]

private theorem directional_coeff_zero_of_degree_le {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) (α β : K) (lam : ArithmeticCore.D.BinaryPolynomial K) {i : ℕ} (hi : N ≤ i) :
    (ArithmeticCore.D.weightedDirectionalDerivative G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [coeff_directional_derivative2, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem directional_coeff_homogeneous {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) (ha : 1 ≤ a) (α β : K) {lam : ArithmeticCore.D.BinaryPolynomial K}
    (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((ArithmeticCore.D.weightedDirectionalDerivative G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have hMulSuccLe : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 hMulSuccLe
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have hProductHom := lambdaHomogeneous.mul ((hG.hom (i + 1) hi).mul
      (is_homogeneous_nat_cast_add_one (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at hProductHom
    rw [coeff_directional_derivative2]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at hProductHom
    exact (t1.add t2).add hProductHom
  · rw [directional_coeff_zero_of_degree_le hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem directional_coeff_zero_of_weight_lt {a N : ℕ} {G : (ArithmeticCore.D.BinaryPolynomial K)[X]}
    (hG : ArithmeticCore.D.WeightedMonicForm a N G) (ha : 1 ≤ a) (α β : K) (lam : ArithmeticCore.D.BinaryPolynomial K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (ArithmeticCore.D.weightedDirectionalDerivative G α β lam).coeff i = 0 := by
  refine directional_coeff_zero_of_degree_le hG α β lam (not_lt.mp fun h => ?_)
  have hMulSuccLe : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at hMulSuccLe
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem dehomogenize_directional_derivative (G : (ArithmeticCore.D.BinaryPolynomial K)[X]) (α β : K)
    (lam : ArithmeticCore.D.BinaryPolynomial K) :
    dehomogenize (ArithmeticCore.D.weightedDirectionalDerivative G α β lam) = C (C α) * dehomogenize
        (ArithmeticCore.D.coefficientPartialDerivative 0 G) +
      C (C β) * innerDerivative (dehomogenize G) +
        C (dehomogenizeBinaryForm lam) * derivative (dehomogenize G) := by
  rw [← dehomogenize_partial_one, derivative_dehomogenize]
  simp [ArithmeticCore.D.weightedDirectionalDerivative, dehomogenize, dehomogenizeBinaryForm, Polynomial.map_add, Polynomial.map_mul]

theorem exists_auxiliary_curve_data {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {wittPoly2 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : WittCurveData p K a N wittPoly2 C0) :
    ∃ b : K[X][X], TowerCurveData p a N (dehomogenize (wittPoly2.map (MvPolynomial.map wittReduction))) b
      (dehomogenizeTernaryForm C0)
      (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot (wittPoly2.map (MvPolynomial.map wittReduction))
        (derivative (wittPoly2.map (MvPolynomial.map wittReduction))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.exists_decomp
  set G := wittPoly2.map (MvPolynomial.map wittReduction) with hGEq2
  have hF := hd.polyData
  have hm := dehomogenize_monic hF
  have hIndexWeightEq := nat_degree_dehomogenize_eq hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := upper_companion_is_homogeneous hF (is_homogeneous_derivative_coeff hF)
    fun i hi => derivative_coeff_eq_zero_of_weight_lt2 hF hi
  have hΦ := upper_companion_is_homogeneous hF
    (directional_coeff_homogeneous hF ha α β hd.lamHomogeneous)
    fun i hi => directional_coeff_zero_of_weight_lt hF ha α β lam hi
  have hnorm : dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (dehomogenize G) (derivative (dehomogenize G))) := by
    rw [derivative_dehomogenize]
    exact map_norm_adjoin_root (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hCompanionDegreeEq : (dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [nat_degree_dehomogenize_binary_eq hD hL.eval_companion]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨derivativeNormCofactor _ hm, ha, hN2, hm, hIndexWeightEq, weighted_bound_dehomogenize hF,
    irreducible_dehomogenize hF hd.irreducible, hnorm, hCompanionDegreeEq,
    weighted_bound_norm_multiplier hm hIndexWeightEq (by omega) (weighted_bound_dehomogenize hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact dvd_norm_sub_cofactor_mul_derivative _ hm
  · convert weighted_bound_dehomogenize_ternary hL.isWeightedHomogeneous_of_exactWeight using 1; push_cast; ring
  · have h1 : dehomogenizeTernaryForm (MvPolynomial.pderiv 1 (threeVariableEmbedding G)) =
        derivative (dehomogenize G) := by
      rw [← derivative_dehomogenize_ternary, dehomogenize_ternary_of_nested]
    have h2 := dehomogenize_ternary_of_nested G
    have h3 : dehomogenizeTernaryForm (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [dehomogenizeTernaryForm]
    rw [derivative_dehomogenize_ternary, hL.pderiv_eq 1, map_curve_invariant, ← hGEq2]
    simp only [dehomogenizeTernaryForm] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : dehomogenizeTernaryForm (MvPolynomial.pderiv 2 (threeVariableEmbedding G)) =
        innerDerivative (dehomogenize G) := by
      rw [← coeff_derivative_dehomogenize_ternary, dehomogenize_ternary_of_nested]
    have h2 := dehomogenize_ternary_of_nested G
    have h3 : dehomogenizeTernaryForm (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [dehomogenizeTernaryForm]
    rw [coeff_derivative_dehomogenize_ternary, hL.pderiv_eq 2, map_curve_invariant, ← hGEq2]
    simp only [dehomogenizeTernaryForm] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, innerXPowPred]
  · refine ⟨C (dehomogenizeBinaryForm lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ hRootCondition => ?_⟩
    have key : AdjoinRoot.mk (dehomogenize G)
        ((C (dehomogenizeBinaryForm lam) - C (C ((a : K) * α)) * X) * derivative (dehomogenize G) +
          C (C β - C α * X) * innerDerivative (dehomogenize G)) =
        AdjoinRoot.mk (dehomogenize G) (dehomogenize (ArithmeticCore.D.weightedDirectionalDerivative G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := dehomogenized_weighted_euler hF
      rw [dehomogenize_directional_derivative]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : dehomogenizeBinaryForm (ArithmeticCore.D.normInAdjoinRoot G (ArithmeticCore.D.weightedDirectionalDerivative G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (dehomogenize G)
          (dehomogenize (ArithmeticCore.D.weightedDirectionalDerivative G α β lam))) :=
      map_norm_adjoin_root (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at hRootCondition
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at hCompanionDegreeEq
      omega
    have := hd.commonDivisor (homogenizeBinary2 h.natDegree h) (homogenize_dvd_of_dvd_dehomogenize hD hΔ)
      (homogenize_dvd_of_dvd_dehomogenize hΦ hRootCondition)
    rwa [total_degree_homogenize_binary h0] at this

end ArithBounds.Curves2
