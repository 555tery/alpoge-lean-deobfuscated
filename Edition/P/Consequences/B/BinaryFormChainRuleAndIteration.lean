/- Reading edition
Proves chain rules for binary forms, relates dehomogenization to differentiation and
coefficients, and establishes composition and homogeneity identities for projective
preimage forms.
-/

module
public import P.Consequences.P.ProjectiveIteratesAndCoprimeFibers

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial

namespace SquarefreeHomogeneousForm

section Approximation3

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem aeval_smul_of_homogeneous {n : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous n) (c : S) (x : Fin 2 → S) : aeval (c • x) G = c ^ n * aeval x G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← hG.degree_eq_sum_deg_support hm]
  ring

theorem sum_mul_aeval_pderiv_of_homogeneous {n : ℕ} {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n)
    (x : Fin 2 → S) :
    x 0 * aeval x (pderiv 0 G) + x 1 * aeval x (pderiv 1 G) = n * aeval x G := by
  have := congrArg (aeval x) hG.sum_X_mul_pderiv
  simpa [Fin.sum_univ_two] using this

theorem pderiv_bind_one (Ψ : Fin 2 → MvPolynomial (Fin 2) R) (G : MvPolynomial (Fin 2) R)
    (i : Fin 2) : pderiv i (bind₁ Ψ G) = ∑ j, bind₁ Ψ (pderiv j G) * pderiv i (Ψ j) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    fin_cases j <;> simp [Fin.sum_univ_two, hp, pderiv_X, Pi.single_apply] <;> ring

theorem scaled_chain_rule_at_homogeneous_zero {Ψ : Fin 2 → MvPolynomial (Fin 2) R} {n : ℕ}
    {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous n) {x y : Fin 2 → S}
    (hy : ∀ j, aeval x (Ψ j) = y j) (hGNonneg : aeval y G = 0) :
    y 1 * aeval x (pderiv 0 (bind₁ Ψ G)) = aeval y (pderiv 0 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1))) ∧
      y 0 * aeval x (pderiv 0 (bind₁ Ψ G)) = -(aeval y (pderiv 1 G) *
        (y 1 * aeval x (pderiv 0 (Ψ 0)) - y 0 * aeval x (pderiv 0 (Ψ 1)))) := by
  have hxy : (fun j => aeval x (Ψ j)) = y := funext hy
  have e := sum_mul_aeval_pderiv_of_homogeneous hG y
  rw [hGNonneg, mul_zero] at e
  simp only [pderiv_bind_one, Fin.sum_univ_two, map_add, map_mul, aeval_bind₁, hxy]
  constructor
  · linear_combination aeval x (pderiv 0 (Ψ 1)) * e
  · linear_combination aeval x (pderiv 0 (Ψ 0)) * e

end Approximation3

section PrimeSplitting

variable {F : Type} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem aeval_dehomogenize_one3 (G : MvPolynomial (Fin 2) F) (a : K) :
    Polynomial.aeval a (ProjectiveDynamics.dehomogenize4 G) = aeval ![a, 1] G := by
  have : (Polynomial.aeval a).comp (aeval ![Polynomial.X, 1] : MvPolynomial (Fin 2) F →ₐ[F] _) =
      aeval ![a, 1] := by
    ext e; fin_cases e <;> simp
  exact DFunLike.congr_fun this G

theorem derivative_dehomogenize_one (G : MvPolynomial (Fin 2) F) :
    Polynomial.derivative (ProjectiveDynamics.dehomogenize4 G) = ProjectiveDynamics.dehomogenize4 (pderiv 0 G) := by
  simp only [ProjectiveDynamics.dehomogenize4]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    fin_cases j
    · simp [hp, pderiv_X]; ring
    · simp [hp, pderiv_X]

theorem dehomogenize_one_eq_sum_support (G : MvPolynomial (Fin 2) F) :
    ProjectiveDynamics.dehomogenize4 G =
      ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 0) := by
  conv_lhs => rw [G.as_sum]
  simp only [ProjectiveDynamics.dehomogenize4, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Polynomial.C_eq_algebraMap]

theorem natDegree_dehomogenize_one_le {n : ℕ} {G : MvPolynomial (Fin 2) F} (hG : G.IsHomogeneous n) :
    (ProjectiveDynamics.dehomogenize4 G).natDegree ≤ n := by
  rw [dehomogenize_one_eq_sum_support]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  omega

theorem coeff_dehomogenize_one_eq_eval {n : ℕ} {G : MvPolynomial (Fin 2) F}
    (hG : G.IsHomogeneous n) : (ProjectiveDynamics.dehomogenize4 G).coeff n = eval ![1, 0] G := by
  rw [dehomogenize_one_eq_sum_support, Polynomial.finsetSum_coeff, eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  have := hG (mem_support_iff.mp hm)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
  rw [Polynomial.coeff_C_mul_X_pow, Fin.prod_univ_two]
  by_cases h : m 1 = 0
  · have h0 : n = m 0 := by omega
    simp [h, h0]
  · have h0 : n ≠ m 0 := by omega
    simp [h, h0]

end PrimeSplitting

end SquarefreeHomogeneousForm

open SquarefreeHomogeneousForm

namespace ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d)

theorem iterate_forms_one : f.iterateForms 1 = f.form := by
  funext e; simp [iterateForms]

theorem iterate_forms_add (a b : ℕ) (e : Fin 2) :
    f.iterateForms (a + b) e = bind₁ (f.iterateForms b) (f.iterateForms a e) := by
  induction a generalizing e with
  | zero => simp [iterateForms]
  | succ a ih =>
    rw [Nat.succ_add]
    change bind₁ (f.iterateForms (a + b)) (f.form e) =
      bind₁ (f.iterateForms b) (bind₁ (f.iterateForms a) (f.form e))
    rw [bind₁_bind₁, show f.iterateForms (a + b) = _ from funext ih]

theorem preimage_form_add (β : F) (a b : ℕ) :
    f.preimageForm β (a + b) = bind₁ (f.iterateForms b) (f.preimageForm β a) := by
  simp [preimageForm, iterate_forms_add]

theorem preimage_form_isHomogeneous (β : F) (i : ℕ) :
    (f.preimageForm β i).IsHomogeneous (d ^ i) :=
  (iterate_forms_isHomogeneous f i 0).sub ((iterate_forms_isHomogeneous f i 1).C_mul β)

end ProjectiveDynamics

end ArithmeticResults
