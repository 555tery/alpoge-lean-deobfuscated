/- Reading edition
Derives closure properties of bounded integer polynomials under monotonicity, variables,
products, partial derivatives, renaming and finite sums, then shows every stage polynomial
is bounded at level (g+2)²⁰.
-/

import P.Arithmetic.S.StagePolynomialBoundsAndClearingStatements

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta Indices2

namespace UnivariateRelationBound

lemma mono (hB : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB σ σ g g' P P).1 h hP

lemma bounded_X_level_one (hB : PolynomialBoundProperties) {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma bounded_mul69 (hB : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma bounded_pderiv5 (hB : PolynomialBoundProperties) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (i : σ) : Bounded2 (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma bounded_rename61 (hB : PolynomialBoundProperties) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma bounded_finset_sum10 (hB : PolynomialBoundProperties) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma three_mul_add_two_le_twentieth_power (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end UnivariateRelationBound

open UnivariateRelationBound in
theorem stage_polynomial_bounded : UnivariateRelationBound := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := three_mul_add_two_le_twentieth_power g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (bounded_rename61 hB (hρ i) _)
  · simp only [tangentEquation, Option.elim]
    refine mono hB ?_ (bounded_finset_sum10 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      bounded_mul69 hB (bounded_rename61 hB (bounded_pderiv5 hB (hρ i) _) _)
        (bounded_mul69 hB (bounded_X_level_one hB _) (bounded_X_level_one hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
