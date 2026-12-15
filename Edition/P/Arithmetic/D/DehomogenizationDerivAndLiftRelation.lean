/- Reading edition
Develops coefficientwise derivatives, Euler identities, weighted degree bounds, and
discriminant Bézout cofactors under dehomogenization to prove an existential polynomial
relation for Witt lifts from resultant homogeneity.
-/

import P.Arithmetic.A.AdjoinRootNormBaseChange
import P.Arithmetic.D.DehomogenizationOfBinaryForms
import P.Arithmetic.W.WeightedHomogeneityOfAdjoinRootNorm

noncomputable section
namespace ArithmeticCore.D
open Polynomial

variable {K : Type} [Field K]

theorem coeff_inner_derivative (u : K[X][X]) (i : ℕ) : (coeffwiseDerivative2 u).coeff i = derivative (u.coeff i) := by
  simp only [coeffwiseDerivative2, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem coeffDeriv_add (u v : K[X][X]) : coeffwiseDerivative2 (u + v) = coeffwiseDerivative2 u + coeffwiseDerivative2 v := by
  ext1 i; simp [coeff_inner_derivative]

theorem coeffDeriv_C (c : K[X]) : coeffwiseDerivative2 (C c) = C (derivative c) := by
  ext1 i; rw [coeff_inner_derivative, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffDeriv_mul_X (u : K[X][X]) : coeffwiseDerivative2 (u * X) = coeffwiseDerivative2 u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_inner_derivative]

theorem coeffDeriv_mul_C (u : K[X][X]) (c : K[X]) : coeffwiseDerivative2 (u * C c) = coeffwiseDerivative2 u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_inner_derivative, coeff_mul_C, derivative_mul]

theorem derivative_dehomog (F : BinaryPolynomial K) : derivative (dehomogenize2 F) = dehomogenize2 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogenize2]
  | add P Q hP hQ => simp only [dehomogenize2, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogenize2, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem derivative_dehomog3 (P : MvPolynomial (Fin 3) K) : derivative (specializeCorrection P) = specializeCorrection (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [specializeCorrection]
  | add P Q hP hQ => simp only [specializeCorrection, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [specializeCorrection, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem coeffDeriv_dehomog3 (P : MvPolynomial (Fin 3) K) : coeffwiseDerivative2 (specializeCorrection P) = specializeCorrection (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [specializeCorrection, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, coeffDeriv_C]
  | add P Q hP hQ => simp only [specializeCorrection, map_add, coeffDeriv_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [specializeCorrection, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, coeffDeriv_mul_X, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, coeffDeriv_mul_C, hP]; ring

theorem coeff_coeffwise_pderiv2 (i : Fin 2) (G : (BinaryPolynomial K)[X]) (n : ℕ) : (coefficientPartialDerivative i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [coefficientPartialDerivative, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem derivative_dehomogPoly (G : (BinaryPolynomial K)[X]) : derivative (dehomogenizePermuted G) = dehomogenizePermuted (derivative G) := by
  simp only [dehomogenizePermuted, derivative_map]

theorem dehomogPoly_coordDeriv_one (G : (BinaryPolynomial K)[X]) : dehomogenizePermuted (coefficientPartialDerivative 1 G) = coeffwiseDerivative2 (dehomogenizePermuted G) := by
  ext1 n; rw [coeff_dehomogenizePermuted, coeff_inner_derivative, coeff_dehomogenizePermuted, coeff_coeffwise_pderiv2, derivative_dehomog]

theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem euler_identity_weighted_form {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    C (MvPolynomial.X 0) * coefficientPartialDerivative 0 G + C (MvPolynomial.X 1) * coefficientPartialDerivative 1 G + C (a : BinaryPolynomial K) * (X * derivative G) =
      C ((a * N : ℕ) : BinaryPolynomial K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_coeffwise_pderiv2, coeff_X_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : BinaryPolynomial K) + (a : BinaryPolynomial K) * n = ((a * N : ℕ) : BinaryPolynomial K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem euler_identity_dehomog {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) :
    dehomogenizePermuted (coefficientPartialDerivative 0 G) + C X * coeffwiseDerivative2 (dehomogenizePermuted G) + C (a : K[X]) * (X * derivative (dehomogenizePermuted G)) =
      C ((a * N : ℕ) : K[X]) * dehomogenizePermuted G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (euler_identity_weighted_form hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← dehomogPoly_coordDeriv_one]
  simpa [dehomogenizePermuted] using e

private theorem map_toTrivariate {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (embedCurveThreeVars G) = embedCurveThreeVars (G.map (MvPolynomial.map f)) := by
  simp only [embedCurveThreeVars, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem dehomog3_toTrivariate (G : (BinaryPolynomial K)[X]) : specializeCorrection (embedCurveThreeVars G) = dehomogenizePermuted G := by
  rw [specializeCorrection, embedCurveThreeVars, dehomogenizePermuted, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem laurent_poly_zero2 (a : ℕ) (n : ℤ) : LaurentPoly a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem laurent_poly_one (a : ℕ) : LaurentPoly a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem weightedDegBound_iff_coeff {a : ℕ} {n : ℤ} {u : K[X][X]} :
    LaurentPoly a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem laurent_poly_const_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (c : K[X]) : LaurentPoly a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem laurent_poly_sum2 (h0 : WeightedMulStatement) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, LaurentPoly a n (f i)) : LaurentPoly a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (LaurentPoly a n) (fun u v hu hv => ((h0 K a).2.1 n u v hu hv).1) (laurent_poly_zero2 a n) hf

theorem laurent_poly_pow (h0 : WeightedMulStatement) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : LaurentPoly a n u) (k : ℕ) : LaurentPoly a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using laurent_poly_one (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem weightedDegBound_dehomogPoly {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) : LaurentPoly a (a * N) (dehomogenizePermuted G) := by
  intro i hi
  rw [coeff_dehomogenizePermuted] at hi ⊢
  by_cases hILe5 : i ≤ N
  · have h1 := nat_degree_dehomogenize_le2 (hG.hom i hILe5)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hILe5]
    have h3 : ((dehomogenize2 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [dehomogenize2])).elim

theorem dehomog3_eq_sum (P : MvPolynomial (Fin 3) K) :
    specializeCorrection P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [specializeCorrection, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem weightedDegBound_dehomog3 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (hMul7 a) e) :
    LaurentPoly a e (specializeCorrection P) := by
  rw [weightedDegBound_iff_coeff]
  intro i j hij
  rw [dehomog3_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, hMul7] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def normCofactor (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem dvd_norm_derivative_sub (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - normCofactor G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hAevalChiZero : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hIndexWeightEq : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, hIndexWeightEq, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at hAevalChiZero
  have hb : AdjoinRoot.mk G (normCofactor G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [normCofactor, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hAevalChiZero

theorem weightedDegBound_derivNormCofactor (h0 : WeightedMulStatement) (hZero10 : charpolyCoeffDegreeBound) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hIndexWeightEq : G.natDegree = N)
    (hN : 1 ≤ N) (hw : LaurentPoly a (a * N) G) : LaurentPoly a (a * (N - 1) * (N - 1)) (normCofactor G hG) := by
  have hw' : LaurentPoly a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : LaurentPoly a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine laurent_poly_sum2 h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, hIndexWeightEq] at hk
  have hc := laurent_poly_const_mul (laurent_poly_pow h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := hZero10 K a N (a * (N - 1)) G (derivative G) hG hIndexWeightEq hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem natCast_add_one_homogeneous (n : ℕ) : ((n : BinaryPolynomial K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem is_homogeneous_coeff_derivative2 {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (natCast_add_one_homogeneous (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_derivative_eq_zero_of_weight_lt2 {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_directionalDeriv (G : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K) (i : ℕ) :
    (weightedDirectionalDerivative G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : BinaryPolynomial K) + 1)) := by
  simp [weightedDirectionalDerivative, coeff_coeffwise_pderiv2, coeff_derivative]

theorem coeff_directionalDeriv_eq_zero_of_ge {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (α β : K) (lam : BinaryPolynomial K) {i : ℕ}
    (hi : N ≤ i) : (weightedDirectionalDerivative G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [coeff_directionalDeriv, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem isHomogeneous_coeff_directionalDeriv {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (ha : 1 ≤ a) (α β : K)
    {lam : BinaryPolynomial K} (lambdaHomogeneous : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((weightedDirectionalDerivative G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have hMulSuccLe : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 hMulSuccLe
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have hProductHom := lambdaHomogeneous.mul ((hG.hom (i + 1) hi).mul (natCast_add_one_homogeneous (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at hProductHom
    rw [coeff_directionalDeriv]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at hProductHom
    exact (t1.add t2).add hProductHom
  · rw [coeff_directionalDeriv_eq_zero_of_ge hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_directionalDeriv_eq_zero_of_lt {a N : ℕ} {G : (BinaryPolynomial K)[X]} (hG : WeightedMonicForm a N G) (ha : 1 ≤ a) (α β : K) (lam : BinaryPolynomial K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (weightedDirectionalDerivative G α β lam).coeff i = 0 := by
  refine coeff_directionalDeriv_eq_zero_of_ge hG α β lam (not_lt.mp fun h => ?_)
  have hMulSuccLe : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at hMulSuccLe
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem dehomogPoly_directionalDeriv (G : (BinaryPolynomial K)[X]) (α β : K) (lam : BinaryPolynomial K) :
    dehomogenizePermuted (weightedDirectionalDerivative G α β lam) = C (C α) * dehomogenizePermuted (coefficientPartialDerivative 0 G) + C (C β) * coeffwiseDerivative2 (dehomogenizePermuted G) + C (dehomogenize2 lam) * derivative (dehomogenizePermuted G) := by
  rw [← dehomogPoly_coordDeriv_one, derivative_dehomogPoly]
  simp [weightedDirectionalDerivative, dehomogenizePermuted, dehomogenize2, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem exists_lift_relation_of_res_hom (h0 : WeightedMulStatement) (hZero10 : charpolyCoeffDegreeBound)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (BinaryPolynomial K)[X]}, WeightedMonicForm a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (normInAdjoinRoot G H).IsHomogeneous (N * w)) : LiftCongruenceExistsStatement := by
  intro p _ K _ _ _ a N hN3 C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := dehomogenize_permuted_monic hF
  have hIndexWeightEq := nat_degree_dehomogenize_permuted hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (is_homogeneous_coeff_derivative2 hF) (fun i hi => coeff_derivative_eq_zero_of_weight_lt2 hF hi)
  have hΦ := hres hF (isHomogeneous_coeff_directionalDeriv hF ha α β hd.lambdaHomogeneous) (fun i hi => coeff_directionalDeriv_eq_zero_of_lt hF ha α β lam hi)
  have hnorm : dehomogenize2 (normInAdjoinRoot (hN3.map (MvPolynomial.map wittConstCoeff)) (derivative (hN3.map (MvPolynomial.map wittConstCoeff)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff)))
        (derivative (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff))))) := by
    rw [derivative_dehomogPoly]; exact map_adjoin_root_norm_mk (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hNatDegreeEq : (dehomogenize2 (normInAdjoinRoot (hN3.map (MvPolynomial.map wittConstCoeff)) (derivative (hN3.map (MvPolynomial.map wittConstCoeff))))).natDegree =
      a * N * (N - 1) := by
    rw [nat_degree_dehomogenize_eq2 hD hL.hDiscNe7]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨normCofactor _ hm, ?_⟩
  refine ⟨ha, hN2, hm, hIndexWeightEq, weightedDegBound_dehomogPoly hF, irreducible_dehomogenize_permuted hF hd.geometricallyIrreducible, hnorm, hNatDegreeEq,
    weightedDegBound_derivNormCofactor h0 hZero10 hm hIndexWeightEq (by omega) (weightedDegBound_dehomogPoly hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact dvd_norm_derivative_sub _ hm
  · have := weightedDegBound_dehomog3 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : specializeCorrection (MvPolynomial.pderiv 1 (embedCurveThreeVars (hN3.map (MvPolynomial.map wittConstCoeff)))) =
        derivative (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff))) := by rw [← derivative_dehomog3, dehomog3_toTrivariate]
    have h2 := dehomog3_toTrivariate (hN3.map (MvPolynomial.map wittConstCoeff))
    have h3 : specializeCorrection (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [specializeCorrection]
    rw [derivative_dehomog3, hL.hPderivC 1, map_toTrivariate]
    simp only [specializeCorrection] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : specializeCorrection (MvPolynomial.pderiv 2 (embedCurveThreeVars (hN3.map (MvPolynomial.map wittConstCoeff)))) =
        coeffwiseDerivative2 (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff))) := by rw [← coeffDeriv_dehomog3, dehomog3_toTrivariate]
    have h2 := dehomog3_toTrivariate (hN3.map (MvPolynomial.map wittConstCoeff))
    have h3 : specializeCorrection (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [specializeCorrection]
    rw [coeffDeriv_dehomog3, hL.hPderivC 2, map_toTrivariate]
    simp only [specializeCorrection] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, htPos2]
  · refine ⟨C (dehomogenize2 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ hEval => ?_⟩
    have key : AdjoinRoot.mk (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff)))
        ((C (dehomogenize2 lam) - C (C ((a : K) * α)) * X) * derivative (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff))) +
          C (C β - C α * X) * coeffwiseDerivative2 (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff)))) =
        AdjoinRoot.mk (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff))) (dehomogenizePermuted (weightedDirectionalDerivative (hN3.map (MvPolynomial.map wittConstCoeff)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := euler_identity_dehomog hF
      rw [dehomogPoly_directionalDeriv]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : dehomogenize2 (normInAdjoinRoot (hN3.map (MvPolynomial.map wittConstCoeff)) (weightedDirectionalDerivative (hN3.map (MvPolynomial.map wittConstCoeff)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (dehomogenizePermuted (hN3.map (MvPolynomial.map wittConstCoeff)))
          (dehomogenizePermuted (weightedDirectionalDerivative (hN3.map (MvPolynomial.map wittConstCoeff)) α β lam))) :=
      map_adjoin_root_norm_mk (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at hEval
    have hD0 : dehomogenize2 (normInAdjoinRoot (hN3.map (MvPolynomial.map wittConstCoeff)) (derivative (hN3.map (MvPolynomial.map wittConstCoeff)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at hNatDegreeEq; omega
    have hZero10 : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (mapFilt h.natDegree h) (homogenize_dvd_of_dvd_dehomogenize2 hD hΔ) (homogenize_dvd_of_dvd_dehomogenize2 hΦ hEval)
    rwa [total_degree_homogenize hZero10] at this

theorem exists_lift_relation (h0 : WeightedMulStatement) (hZero10 : charpolyCoeffDegreeBound) : LiftCongruenceExistsStatement :=
  exists_lift_relation_of_res_hom h0 hZero10 fun hG hH hRel => adjoin_root_norm_is_homogeneous hG hH hRel

end ArithmeticCore.D
