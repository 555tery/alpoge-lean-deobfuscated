/- Reading edition
Establishes evaluation, composition, binding, and derivative compatibility lemmas for
prepended and coordinate-restricted multivariate polynomials, along with algebraic
independence over ℚ of shifted coordinate generators in multivariate complex power series.
-/

import P.Arithmetic.C.CountableComplexEmbeddingExtensions
import P.Arithmetic.A.AdicSimpleRootLifting

noncomputable section

namespace ArithmeticCore.SearchHeights2.RealizationExistenceStep

open MvPolynomial V.SchemeSetting2

theorem ringHom_comp_aeval {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem prepend_zero {R : Type} (a : R) (v : ℕ → R) : prepend a v 0 = a := rfl

@[simp] theorem prepend_succ {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : prepend a v (l + 1) = v l := rfl

theorem comp_prepend {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ prepend a v = prepend (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem comp_select_coords {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ selectCoordinates T v = selectCoordinates T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, selectCoordinates, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem eval_aeval_prepend_X {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (prepend Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (prepend a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, ringHom_comp_aeval, comp_prepend]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem derivative_aeval_prepend_X {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (prepend Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (prepend Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem val_eq_aeval_val_x (hC : SignedPolynomialCorrectness) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : SearchProcedure2) :
    p.val x = aeval x (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem derivative_val_x_eq_pderiv (hC : SignedPolynomialCorrectness) (p : SearchProcedure2) (l : ℕ) :
    SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (p.partialDerivative l) = pderiv l (SearchProcedure2.val X p) :=
  (hC p p).2.2.2.1 l

theorem aeval_prepend_select_eq_bind {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (prepend (z i) (selectCoordinates T z)) p = aeval z (bind₁ (prepend (X i) (selectCoordinates T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (prepend (X i) (selectCoordinates T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      prepend (z i) (selectCoordinates T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (comp_select_coords (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [prepend_succ, prepend_succ, this, hz]
  rw [h]

theorem aeval_x_eq_map_rat_cast {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem algIndep_shifted_mvPowerSeries_X {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ringHom_comp_aeval, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [ringHom_comp_aeval, map_zero, h] at this
  rw [aeval_x_eq_map_rat_cast] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end ArithmeticCore.SearchHeights2.RealizationExistenceStep
