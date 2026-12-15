/- Reading edition
Establishes algebraicity over a transcendental parameter, derives the bivariate evaluation
chain rule, and shows that a Riccati solution preserves polynomial vanishing under twisted
differentiation.
-/

import Mathlib
import P.AdditionalResults.D.DerivationTransportMatrixDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.M.CovariantFrameCriterion

open Polynomial

noncomputable section

section Field

variable {ackermannBound2 K : Type} [Field ackermannBound2] [Field K] [Algebra ackermannBound2 K]

theorem transcendental_of_deriv_ne_zero2 [CharZero ackermannBound2] (hInvol : Derivation ackermannBound2 K K) (l : K) (hdl : hInvol l ≠ 0) :
    Transcendental ackermannBound2 l := by
  intro halg
  have hint : IsIntegral ackermannBound2 l := halg.isIntegral
  have hsep : (minpoly ackermannBound2 l).Separable := (minpoly.irreducible hint).separable
  have h1 := hInvol.map_aeval (minpoly ackermannBound2 l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval ackermannBound2 l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_over_transcendental_adjoin (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin ackermannBound2 {s}) K) (hl : Transcendental ackermannBound2 l)
    (r : K) : IsAlgebraic (Algebra.adjoin ackermannBound2 {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin ackermannBound2 {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin ackermannBound2 {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin ackermannBound2 {s}) (IntermediateField.adjoin ackermannBound2 {s}) K
  have h2 : Algebra.trdeg ackermannBound2 K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk ackermannBound2 ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent ackermannBound2 (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent ackermannBound2 (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin ackermannBound2 (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (ackermannBound2[X])[X]) : K := G.eval₂ (aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K).toRingHom r

def coeffwiseDerivative3 (G : (ackermannBound2[X])[X]) : (ackermannBound2[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra ackermannBound2 K] in
theorem coeff_coefficient_derivative (G : (ackermannBound2[X])[X]) (i : ℕ) : (coeffwiseDerivative3 G).coeff i = derivative (G.coeff i) := by
  simp only [coeffwiseDerivative3, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem ev_C8 (l r : K) (c : ackermannBound2[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ev_X (l r : K) : ev l r (X : (ackermannBound2[X])[X]) = r := by simp [ev]

theorem ev_add (l r : K) (G H : (ackermannBound2[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem ev_mul (l r : K) (G H : (ackermannBound2[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem ev_substitution (l r : K) (G H : (ackermannBound2[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem ev_X_sq (l r : K) : ev l r ((X : (ackermannBound2[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem ev_monomial2 (l r : K) (n : ℕ) (c : ackermannBound2[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivation_ev (hInvol : Derivation ackermannBound2 K K) (l r : K) (G : (ackermannBound2[X])[X]) :
    hInvol (ev l r G) = ev l r (coeffwiseDerivative3 G) * hInvol l + ev l r (derivative G) * hInvol r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : coeffwiseDerivative3 (p + q) = coeffwiseDerivative3 p + coeffwiseDerivative3 q := by ext i; simp [coeff_coefficient_derivative]
    rw [ev_add, map_add, hp, hq, this, derivative_add, ev_add, ev_add]; ring
  | monomial n c =>
    have : coeffwiseDerivative3 (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [coeff_coefficient_derivative, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, ev_monomial2, ev_monomial2, ev_monomial2, Derivation.leibniz,
      Derivation.leibniz_pow, hInvol.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def picardFuchsOperator (G : (ackermannBound2[X])[X]) : (ackermannBound2[X])[X] :=
  C (2 * X * (X - 1)) * coeffwiseDerivative3 G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem ev_twisted_derivative_eq_zero [CharZero ackermannBound2] (hInvol : Derivation ackermannBound2 K K) (l r : K) (hdl : hInvol l ≠ 0)
    (hInvNe : 2 * l * (l - 1) * hInvol r + hInvol l * (l ^ 2 - l + r ^ 2) = 0) (G : (ackermannBound2[X])[X])
    (hG : ev l r G = 0) : ev l r (picardFuchsOperator G) = 0 := by
  have hE := derivation_ev hInvol l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (picardFuchsOperator G) = 2 * l * (l - 1) * ev l r (coeffwiseDerivative3 G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [picardFuchsOperator, ev_substitution, ev_mul, ev_mul, ev_add, ev_C8, ev_C8, ev_X_sq]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : hInvol l * ev l r (picardFuchsOperator G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * hInvNe
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem exists_ne_zero_ev_eq_zero_of_algebraic (l r : K) (hl : Transcendental ackermannBound2 l) (hr : IsAlgebraic (Algebra.adjoin ackermannBound2 {l}) r) :
    ∃ G : (ackermannBound2[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K) hinj
  have heq : Algebra.adjoin ackermannBound2 {l} = (aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval ackermannBound2 l
  let ψ : Algebra.adjoin ackermannBound2 {l} →+* ackermannBound2[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : ackermannBound2[X] →ₐ[ackermannBound2] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin ackermannBound2 {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {ackermannBound2 : Type} [Field ackermannBound2]

theorem dvd_of_C_dvd_C_mul_primitive (G : (ackermannBound2[X])[X]) (hprim : ∀ c : ackermannBound2[X], C c ∣ G → IsUnit c) (g : ackermannBound2[X]) :
    g ≠ 0 → ∀ h : ackermannBound2[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have hCpDvdProduct : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have hCpPrime : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases hCpPrime.dvd_or_dvd hCpDvdProduct with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem derivative_shifted_pow_mul_base (e : ℕ) :
    derivative ((X + C (1 : ackermannBound2)) ^ e) * (X + C 1) = C (e : ackermannBound2) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem no_polynomial_shifted_square_ode (A : ackermannBound2[X]) (hA : A ≠ 0) (c₁ c₂ : ackermannBound2)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : ackermannBound2[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have hEvalNegOneNeZero : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have hXAddOnePowNeZero : ((X + C 1 : ackermannBound2[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : ackermannBound2) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : ackermannBound2) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * derivative_shifted_pow_mul_base (ackermannBound2 := ackermannBound2) e
    rw [← h2, h, hq]; ring
  have k2 := congrArg (eval (-1)) (mul_left_cancel₀ hXAddOnePowNeZero key)
  simp at k2
  rcases k2 with k2 | k2
  · exact hc (by linear_combination k2)
  · exact hEvalNegOneNeZero k2

end Poly

end

end CyclicIsogenyBounds.M.CovariantFrameCriterion
