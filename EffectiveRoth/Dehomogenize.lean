import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.FinCases

/-!
# Binary form dehomogenization

Reading edition of project 11, P.M29167.

Defines specialization `F(X, 1)` of a binary polynomial `F : MvPolynomial (Fin 2) R`,
recovers homogeneous forms of degree `d` via `Polynomial.homogenize`, establishes
coefficient formulas, degree bounds, base-change compatibility, and proves that
dehomogenization preserves squarefreeness of homogeneous binary forms over a field.
-/

noncomputable section

namespace EffectiveRothReading

open MvPolynomial

-- Project 11 · P.M29167 · lines 9–10
/-- Specialize a binary polynomial `F(X₀, X₁)` to the univariate polynomial `F(X, 1)`. -/
def dehomogenizeBinary (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

section Dehomogenize

variable {R : Type} [CommRing R]

-- Project 11 · P.M29167 · lines 14–16
/-- Homogenizing `F(X, 1)` to degree `d` recovers a homogeneous binary form `F` of degree `d`. -/
theorem homogenize_dehomogenizeBinary {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (dehomogenizeBinary R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

-- Project 11 · P.M29167 · lines 18–21
/-- Every monomial in the support of a homogeneous binary form of degree `d`
has exponent sum `d`. -/
theorem support_exponents_sum_eq_degree {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

-- Project 11 · P.M29167 · lines 23–30
/-- The `k`-th coefficient of `F(X, 1)` is the sum of coefficients of monomials
with `X₀`-degree `k`. -/
theorem dehomogenizeBinary_coeff_sum (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenizeBinary R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [dehomogenizeBinary, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

-- Project 11 · P.M29167 · lines 32–40
/-- For a homogeneous form `F` of degree `d` and `k ≤ d`, the `k`-th coefficient
of `F(X, 1)` is the coefficient of `X₀^k X₁^(d - k)` in `F`. -/
theorem dehomogenizeBinary_coeff {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (dehomogenizeBinary R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (dehomogenizeBinary R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenize_dehomogenizeBinary hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

-- Project 11 · P.M29167 · lines 42–51
/-- Dehomogenizing a homogeneous binary form of degree `d` produces a polynomial
of degree at most `d`. -/
theorem dehomogenizeBinary_natDegree_le {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    (dehomogenizeBinary R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [dehomogenizeBinary_coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := support_exponents_sum_eq_degree hF hm
  rw [ite_eq_right_iff]
  intro
  omega

-- Project 11 · P.M29167 · lines 53–55
/-- Two homogeneous binary forms of degree `d` with equal dehomogenizations are equal. -/
theorem eq_of_dehomogenizeBinary_eq {F G : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : dehomogenizeBinary R F = dehomogenizeBinary R G) : F = G := by
  rw [← homogenize_dehomogenizeBinary hF, ← homogenize_dehomogenizeBinary hG, h]

-- Project 11 · P.M29167 · lines 57–71
/-- Evaluating a homogeneous binary form `F` of degree `d` at `(1, 0)` gives the
coefficient of `X₀^d`. -/
theorem eval_one_zero_eq_coeff {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hmne
    have h := support_exponents_sum_eq_degree hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply hmne
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

-- Project 11 · P.M29167 · lines 73–82
/-- Dehomogenization commutes with base change along a ring homomorphism `φ : R →+* S`. -/
theorem dehomogenizeBinary_map {S : Type} [CommRing S] (φ : R →+* S)
    (F : MvPolynomial (Fin 2) R) :
    dehomogenizeBinary S (MvPolynomial.map φ F) = (dehomogenizeBinary R F).map φ := by
  have h : (dehomogenizeBinary S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (dehomogenizeBinary R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenizeBinary]
    · intro i
      fin_cases i <;> simp [dehomogenizeBinary]
  exact RingHom.congr_fun h F

-- Project 11 · P.M29167 · lines 84–109
/-- Dehomogenization preserves squarefreeness for homogeneous binary forms over a field. -/
theorem squarefree_dehomogenizeBinary {K : Type} [Field K] {F : MvPolynomial (Fin 2) K}
    {d : ℕ} (hF : F.IsHomogeneous d) (hsq : Squarefree F) :
    Squarefree (dehomogenizeBinary K F) := by
  have hF' := homogenize_dehomogenizeBinary hF
  have hFne : dehomogenizeBinary K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hFne (by simpa using hgh)
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hFne (by simpa using hgh)
  have hdeg : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := dehomogenizeBinary_natDegree_le hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) hh0,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have hfac : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, hfac⟩).map (dehomogenizeBinary K)
  rwa [show dehomogenizeBinary K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end Dehomogenize

end EffectiveRothReading
