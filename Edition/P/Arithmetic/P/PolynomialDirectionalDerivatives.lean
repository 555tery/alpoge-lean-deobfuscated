/- Reading edition
Defines directional derivatives of integer multivariate polynomials and proves
substitution, denominator clearing, degree, and coefficient norm estimates.
-/

module
public import P.Arithmetic.S.SmallPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.One.PolynomialDirectionalCalculus
open MvPolynomial ArithmeticCore.UniformSelection.PolyNorms

section FiniteIndex2
variable {τ : Type} [Fintype τ]

def directionalDeriv (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem directional_deriv_add (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P + Q) = directionalDeriv x v P + directionalDeriv x v Q := by
  simp [directionalDeriv, add_mul, Finset.sum_add_distrib]

theorem directional_deriv_sub (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P - Q) = directionalDeriv x v P - directionalDeriv x v Q := by
  simp [directionalDeriv, sub_mul, Finset.sum_sub_distrib]

theorem directional_deriv_C (z : ℤ) : directionalDeriv x v (C z) = 0 := by simp [directionalDeriv]

theorem directional_deriv_X [DecidableEq τ] (u : τ) : directionalDeriv x v (X u) = v u := by
  simp [directionalDeriv, pderiv_X, Pi.single_apply]

theorem directional_deriv_mul (P Q : MvPolynomial τ ℤ) :
    directionalDeriv x v (P * Q) = aeval x P * directionalDeriv x v Q + aeval x Q * directionalDeriv x v P := by
  simp only [directionalDeriv, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem directional_deriv_C_mul (z : ℤ) (P : MvPolynomial τ ℤ) : directionalDeriv x v (C z * P) = z * directionalDeriv x v P := by
  rw [directional_deriv_mul, directional_deriv_C]
  simp

theorem directional_deriv_pow (P : MvPolynomial τ ℤ) (n : ℕ) :
    directionalDeriv x v (P ^ n) = n * aeval x P ^ (n - 1) * directionalDeriv x v P := by
  simp only [directionalDeriv, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast, map_pow,
    Finset.mul_sum, mul_assoc]

theorem directional_deriv_sum {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    directionalDeriv x v (∑ i ∈ t, f i) = ∑ i ∈ t, directionalDeriv x v (f i) := by
  simp only [directionalDeriv, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem directional_deriv_single_eq_aeval_pderiv [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    directionalDeriv x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [directionalDeriv]

omit [Fintype τ] in
theorem pderiv_aeval2 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem aeval_aeval5 {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem directional_deriv_aeval2 {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    directionalDeriv x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * directionalDeriv x v (φ l) := by
  simp only [directionalDeriv, pderiv_aeval2, map_sum, map_mul, aeval_aeval5, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end FiniteIndex2

def homogenizeAtScale {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_homogenize_at_scale {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (homogenizeAtScale q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [homogenizeAtScale, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have hScaledMonomialProd : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [hScaledMonomialProd, hc, map_mul, map_pow]
  ring

theorem directional_deriv_homogenize_at_scale {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (homogenizeAtScale q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (directionalDeriv a t) (aeval_homogenize_at_scale q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, directionalDeriv a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, directional_deriv_C_mul, directional_deriv_X]
  have hEvalScaledVar : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [directional_deriv_aeval2] at h
  simp only [e, hEvalScaledVar] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, directional_deriv_C_mul, aeval_X_left_apply] at h
  simpa [directionalDeriv] using h

theorem coeff_l1_norm_C {σ : Type} (z : ℤ) : coeffNatAbsSum5 (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, coeff_l1_norm_monomial]

theorem coeff_l1_norm_X2 {σ : Type} (u : σ) : coeffNatAbsSum5 (X u : MvPolynomial σ ℤ) = 1 :=
  (coeff_l1_norm_monomial (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem coeff_l1_norm_C_mul_X {σ : Type} (z : ℤ) (u : σ) : coeffNatAbsSum5 (C z * X u : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_mul_X_eq_monomial, coeff_l1_norm_monomial]

theorem total_degree_C_mul_X_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem coeff_l1_norm_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P - Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  rw [sub_eq_add_neg]
  exact (coeff_l1_norm_add_le _ _).trans (by rw [coeff_l1_norm_neg])

theorem coeff_l1_norm_sum_le_card_mul {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, coeffNatAbsSum5 (f i) ≤ B) : coeffNatAbsSum5 (∑ i ∈ t, f i) ≤ t.card * B :=
  (coeff_l1_norm_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem total_degree_sum_le {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem coeff_l1_norm_rename_of_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end ArithmeticCore.One.PolynomialDirectionalCalculus
