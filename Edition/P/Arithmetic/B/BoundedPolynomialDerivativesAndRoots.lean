/- Reading edition
Transfers multivariate polynomial size bounds across monotonicity, renaming, partial
derivatives, and optionEquivLeft, reduces roots of nonzero complex polynomials to simple
roots of iterated derivatives, and handles duplicate coordinate lists.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces
import P.Arithmetic.C.CoefficientNormAndBoundedPolyEnum

noncomputable section

namespace ArithmeticCore.SearchHeights2.CoordinateRelationSearchStep

open MvPolynomial V.SchemeSetting2 V.Vojta PolyClosureStep

section Bounds

variable (hB : PolynomialBoundProperties)
include hB

theorem bounded_mono225 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (hB σ σ g g' P P).1 h hP

theorem bounded_rename58 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hB σ τ g g P P
  exact h hP f

theorem bounded_pderiv {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g P P
  exact h hP i

theorem univariate_coeff_bound_of_bounded2 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : Bounded2 g R) :
    UnivariateCoefficientBound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g 0 0
  exact h R hR

theorem bounded_iterate_pderiv {σ : Type} (i : σ) (k : ℕ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 (2 ^ k * g) ((pderiv i)^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    exact bounded_pderiv hB ih i

end Bounds

theorem aeval_option_elim_eq_eval {n : ℕ} (a : ℂ) (t : Fin n → ℂ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o => o.elim a t) G = ((optionEquivLeft ℤ (Fin n) G).map (aeval t).toRingHom).eval a := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem optionEquivLeft_pderiv_none3 {n : ℕ} (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) (pderiv none G) = Polynomial.derivative (optionEquivLeft ℤ (Fin n) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some, mul_comm]

theorem optionEquivLeft_iterate_pderiv_none {n : ℕ} (k : ℕ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) ((pderiv none)^[k] G) = Polynomial.derivative^[k] (optionEquivLeft ℤ (Fin n) G) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', optionEquivLeft_pderiv_none3, ih]

theorem cons_get_eq_comp_finSuccEquiv (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (fun l : Fin (T.length + 1) => x ((i :: T).get l)) =
      (fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length := by
  funext l
  cases l using Fin.cases <;> simp

theorem prepend_select_comp_finSuccEquiv_symm (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (prepend (x i) (selectCoordinates T x) ∘ Fin.val) ∘ (_root_.finSuccEquiv T.length).symm =
      fun o => o.elim (x i) fun l => x (T.get l) := by
  funext o
  cases o with
  | none => simp [prepend]
  | some j =>
    simp only [Function.comp_apply, finSuccEquiv_symm_some, Fin.val_succ, Option.elim_some]
    show selectCoordinates T x j = _
    simp [selectCoordinates]

theorem exists_iterate_deriv_simple_root {p : Polynomial ℂ} {a : ℂ} (hp : p ≠ 0) (ha : p.eval a = 0) :
    ∃ k, k + 1 ≤ p.natDegree ∧ (Polynomial.derivative^[k] p).eval a = 0 ∧
      (Polynomial.derivative^[k + 1] p).eval a ≠ 0 := by
  open Polynomial in
  have hm0 : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).2 ha
  refine ⟨p.rootMultiplicity a - 1, ?_, isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  · rw [Nat.sub_add_cancel hm0, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' p)
  · rw [Nat.sub_add_cancel hm0, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)

theorem dependence_bound_of_not_nodup (s : ℕ) {T : List ℕ} (x : ℕ → ℂ) (h : ¬ T.Nodup) : IsExceptionalOn (s * s + s + 1) T x := by
  rw [List.nodup_iff_injective_get] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, hab, hNonzero⟩ := h
  simp only [List.get_eq_getElem] at hab
  refine ⟨X a - X b, fun h0 => hNonzero (X_injective (sub_eq_zero.1 h0)), ⟨?_, ?_⟩, by simp [hab]⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · show coeffNorm (X a - X b) ≤ _
    have h1 := coeffNorm_add_le8 (X a : MvPolynomial (Fin T.length) ℤ) (-X b)
    rw [coeffNorm_neg2, ← sub_eq_add_neg, X, X, coeffNorm_monomial_one, coeffNorm_monomial_one] at h1
    exact h1.trans ((Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 1 (s * s + s))).trans' le_rfl)

end ArithmeticCore.SearchHeights2.CoordinateRelationSearchStep
